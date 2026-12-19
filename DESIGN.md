# Incr: design and deviations from `stag/docs/incr.md`

Incr implements the `S` signature of `stag/docs/incr.md`: State, Var,
Observer, `read`/`read_with`/`read_result`/`checkpoint`, `node`, `map`/
`map2`/`both`/`bind`, Cutoff, Scope, Clock, Signal (incr.md's Stream) and Expert. It is built on
stag's resumable coroutines. This file records where the implementation
differs from that document, and why.

## Structure (library `sink`)

| File | Contents |
|---|---|
| `graph.stag` | Shared types: `Node_meta` (per-node metadata), `Node_cell` (metadata and typed cache in one block), `Component` (inline per node; cycles carry `Cycle_data`), `Computed` (a computed node's runner and computation state), `Dep`/`Parent` (indexed edges), `Node_value`, `Req`, `Run`, `Start`, `Answer`, the `RUNNER` existential, `State_data`, `Config`, `Stats`, `Handler`, `Violation`, `Cycle_error`. |
| `recompute_heap` | The recompute heap: necessary stale nodes in buckets indexed by height, each node knowing its position (`.stagi`). |
| `scheduler` | Stabilization: the stack of suspended computations, components (cycles), reference-counted necessity, dependency diffing, the adjust-heights heap, fuel and checkpoint decisions (`.stagi`). |
| `running` | Each state's running node (`State_data.current`), the innermost running step (of any state), the check of a body's `Reader.t` against it, and the state id counter (`.stagi`). |
| `scc` | Tarjan's strongly connected components over a component's members and edges, for splits (`.stagi`). |
| `oracle` | The invariant oracle (`Incr.Debug.invariant_violations`), checking every invariant from scratch over every reachable node (`.stagi`). |
| `handle` | `Incr.t['a]`, a nominal one-word handle with an aliasing `Copy`, plus the cell helpers (`.stagi`). |
| `runners` | Runners for body, static (`map`/`map2`/expert), bind and stream nodes, with checkpoints and rollback (`.stagi`). A static runner reads its dependencies that are already up to date in place (`Scheduler.try_read_now`), suspending only on one that isn't, so a recompute of a `map` over a clean node is one step, not a `Need` and a resume per dependency. |
| `view` | `View.t`, a read-only view of the arrays `Graph`'s accessors return (`.stagi`). |
| `incr` | The public API. |
| `memo` | `Memo.t`, keyed queries sharing a node per key (`.stagi`). |
| `trail` | `Trail.t`, a scan's undo log, owned by its runner (`.stagi`). |
| `restart_points` | A scan's restart points and attempts, with the trail marks restarts rewind to (`.stagi`). |
| `first_exn` | Runs cleanups that must all run, raising the first exception after (`.stagi`). |

## The model

A node body is a coroutine `(unit =[Req.t]=> 'a)['k]`. Reading a node that
isn't up to date yields `Need m`. The scheduler then brings `m` up to date
first (it may run other bodies) and resumes the reader, which reads the
cache. If `m` is already up to date, the read returns at once without
yielding.

### Edges and necessity

The graph's maintenance follows Jane Street Incremental (`state.ml`,
`recompute_heap.ml`, `adjust_heights_heap.ml`, `node.ml`), lifted from nodes
to strongly connected components so that it stays linear with cycles.

- **Reads and deps.** Each computation logs its reads in order, repeats
  included, in `reads`: the index of a read locates checkpoints and the
  first dependency that changed. `deps` holds the distinct nodes read, in
  order of first read. `commit` diffs them with stamps (`mark`, `slot`), in
  time linear in the reads.
- **Indexed edges.** While a node is necessary, each of its `deps` lists it
  in its `parents`. Both sides store the other's index (`Dep.parent_index`,
  `Parent.dep_index`, as Incremental's `parent_index`), so an edge is
  removed by an O(1) swap-remove. Observers are indexed the same way, in the
  state's list and in their node's.
- **Components.** Every node is in a `Component.t`: itself alone, or the
  nodes of a cycle. Components are the strongly connected components of the
  committed `deps` (whenever no member is on the stack), so their graph is
  acyclic. A component's members share its height.
- **Necessity is a reference count per component** (Incremental counts
  parents and observers per node): `support` is the number of observers of
  its members plus the linked edges into its members from other components.
  Counting per component is what lets a cycle die: edges within a component
  don't count, so a cycle nothing outside supports has support 0. When the
  count goes 0 → 1, `became_necessary` links the component's members' edges
  depth first and finishes each component children first (setting its height
  from its dependencies', which have theirs by then, and staling members not
  known up to date). When it goes 1 → 0, `drop` unlinks them, which may drop
  others in turn (a worklist). Both are linear in the components they visit.
- **Heights.** The recompute heap is an array of buckets indexed by height:
  O(1) add, remove and move, and a pop that scans up from the lowest
  non-empty height. When a commit links an edge to a dependency at least as
  high, the reader's component is raised, and the adjust-heights heap (also
  height buckets) raises parents above their children in increasing height
  order. A committing component comes down to the height its dependencies
  need, when that is lower, so an edge that flips direction between
  stabilizations doesn't ratchet heights up. Heights still only approximate
  the least ones (parents aren't lowered), so where Incremental raises at
  `max_height_allowed`, a height past twice the number of nodes makes the
  scheduler recompute every necessary component's height from scratch,
  children first (`rebuild_heights`): linear, and amortised over the raises
  that led there (`test/review3_heights.stag`). The bound counts the nodes
  ever made (`next_id`), not the necessary ones: a raise lifts the greatest
  height by at most one, so from a rebuild (heights at most the number of
  necessary components) to the bound takes at least `next_id` raises,
  which pay for the next rebuild; a live count of necessary nodes would be
  one more total to keep in step with every change of necessity.
- **Handlers.** A node with observers goes in the state's `changed` list when
  its value changes (or an observer of it gets a handler), and only those
  nodes' handlers run at the end of a stabilization.

### Invariants

They're written on `Graph.Node_meta`. In short:
- A necessary `Stale` node off the stack is in the heap. Changes propagate
  to parents only (as in Incremental): a node that changes marks its
  parents stale (`parents_stale`), one that doesn't tells no one. So a
  necessary `Clean` node is up to date below the *frontier*, the least
  height of the heap and of the necessary nodes on the stack
  (`Scheduler.frontier`; the stack keeps prefix minima, refreshed when a
  node on it is lowered or becomes necessary; unnecessary ones don't count,
  as necessary nodes don't depend on them): every stale node it could depend
  on is at or above it. It is also up to date if checked since any value
  last stopped holding (`checked_at > stale_at`: `stale_at` moves when a
  value changes or a node is forced to recompute, not when a node is only
  found not known up to date). Otherwise a `Clean` node is verified through
  its reads when read. Every change of a node to `Stale` goes through
  `set_stale`. When the
  state is settled, no necessary `Clean` node has a dependency that changed
  since it was last found up to date (`checked_at`).
- A parent on the stack when a dependency changes runs again once done
  (`rerun`), unless it is the node waiting on that dependency (just below it
  on the stack), which reads the new value. Members of a cycle aren't told
  of each other's changes: their values are `Cycle` while it lasts, and
  splitting it reruns them.
- The `Verifying` and `Running` nodes are exactly those on the stack.
- An edge to a dependency in another component goes to a lower height.
- A necessary node's edges are linked; an unnecessary one's aren't.
- A node never becomes `Clean` over a `Stale` dependency (`become_clean`
  marks it stale again: a dependency can go stale after it was read, when a
  cycle is split and its members recomputed).
- A cycle with a member on the stack is *busy*: its members' values may
  assume a cycle that is about to break, so they aren't up to date for
  nodes outside it, and as a busy cycle reaches the top of the stack (its
  member there waits on everything above), reading one is a cycle with the
  reader. `Scheduler.classify` makes that decision, for reads and
  verification alike. A member of the reader's own cycle is up to date only
  if found so since the cycle last became busy (`Cycle_data.busy_since`).
- A cycle with a member not `Clean` is *unsettled*
  (`Cycle_data.unsettled`, kept by `Scheduler.set_state`, the one way a
  node's state changes, and recounted when a cycle is formed or split): its
  members aren't up to date for nodes outside it either. A member can be
  answered `Cycle` over the recorded edges of another member that is still
  stale and will drop the edge closing the cycle when it recomputes; its
  "checked since the last staleness" stamp doesn't vouch for that member
  (`test/unsettled_cycle.stag`).
- A necessary `Clean` member of a multi-node component (when settled) was
  computed as on a cycle (`cycle_answered`): its value is `Cycle`.

`mark_stale`, `became_necessary`, `drop`, `become_clean` and the component
changes are the only functions that move nodes between these states.

The state keeps no registry of its nodes: one that nothing references (an
old bind right-hand side no longer read) is garbage, not a root.

`Incr.Debug.invariant_violations` (the oracle) returns
`Debug.Violation.t`s. It recomputes from scratch, over every node the
scheduler can reach (from observers, the stack and both heaps, over
dependencies, reads, parents and component members; not just those
observers reach), and compares:
- necessity with reachability from observers over committed deps (the
  members of a busy cycle are needed together, since its edges may not
  close the cycle until its members commit);
- each component's support with a recount;
- components with Tarjan's strongly connected components (when the stack is
  empty);
- heights along edges between components;
- the linking of edges, in both directions;
- `deps` with the distinct `reads`;
- the heap and stack with the states;
- the observer lists with the counts;
- when settled, that necessary `Clean` members of cycles were computed as
  on them.
When the state is *settled* (a stabilization finished and nothing changed
since: no `Var.set`, observer change or queued edit), every necessary node
must also be `Clean` and nothing may be pending. `Idle` alone doesn't imply
that, as observers can be added between stabilizations. Settledness isn't a
flag kept in sync by hand: every queued change and observer change stamps
`mutated_at`, a finished stabilization records the stamp it started at
(`settled_from`), and the state is settled when it isn't stabilizing and no
mutation came after (`Scheduler.settled`). A component waiting to be split
(below) may keep members necessary that no longer are, so necessity is
checked against reachability only for the others. The differential
tests run the oracle after every stabilization and between fuel slices.

### Logical time

`changed_at`, `recomputed_at` and `verified_at` are stamps from one counter,
not stabilization numbers, so a node recomputed twice in one stabilization
(after a cycle is broken, or an abort) is ordered correctly against what read
it. An unnecessary node isn't tracked by staleness, so it is known up to
date only if verified at the state's `verify_epoch`, which moves at the
start of a stabilization and whenever nodes may have become out of date
within one: an abort, or a split whose members computed as on the cycle
(which rerun) were read from outside their component in this stabilization
(`Node_meta.read_out_at`, set on every read path, made or verified, through
`settle_read`, and compared with the member's last computation). A split nothing outside read from doesn't
invalidate other verifications (`test/review3_perf.stag`). This also rules out undetected
cycles: a cycle can only close through a read of a node that isn't up to
date, and such a read pushes it on the stack, where the cycle is found.

### Reads and cycles

Reading a node that isn't up to date yields `Need m`. The scheduler brings
`m` up to date first and resumes the reader, which learns how it was
answered from the graph (`Scheduler.answer`): a cycle if `m` is still on the
stack (so it waits on the reader), or if `m` is in the reader's component (a
known cycle). There's no side channel. A node already up to date and not on a
cycle with the reader is read without yielding.

Cycles follow spreadsheet semantics, independent of evaluation order: every
node of a strongly connected component is `Cycle`.
- When a `Need` finds `m` waiting on the reader (on the stack, or on a busy
  cycle), the strongly connected component of `m` is computed (Tarjan over
  committed deps plus running nodes' new reads) and its nodes' components
  merged, so every member's pending `Need` of another is answered `Cycle`.
  The search is bounded like an adjust-heights pass: a path back to the
  stack through necessary nodes only climbs, so necessary nodes lower than
  every necessary stack node are skipped. Merging the stack segment alone is
  not enough: a running node's old linked edges can pass through nodes off
  the stack, and a component that isn't closed under such paths lets
  heights grow without bound.
- A member of the reader's cycle that has been computed (`Clean`) is read
  as is, without recomputing it; one that is `Stale` is brought up to date.
- `read` and `read_with` of a node on a cycle with the reader, or whose
  value is `Cycle` (it depends on a cycle), yield `Poisoned m`: a body node
  becomes `Cycle` until `m` recovers, when it computes again (a scan
  restarts its epoch from its state before it).
- `read_result` catches only cycles the reader isn't part of: a dependency
  whose value is `Cycle` gives `Value.Cycle`, but a cycle through the reader
  poisons it like `read`.
- Finding a cycle searches the graph of components, not of nodes: a known
  cycle is a single vertex, whose edges out are its `out` list (its
  members' dependencies and running members' new reads, appended as they're
  read, rebuilt after an edge of a member is dropped). It is compacted
  (deduplicated with a per-node mark, pruned of edges within the cycle) by
  each search, and whenever it grows past twice its last compacted length,
  so re-reads of the same dependencies, run after run, keep it within a
  constant factor of the cycle's distinct edges out, each compaction paid
  for by the appends before it (`test/review5_out_growth.stag`). The cycle's components are merged into
  the one with the most members (small into large), whose support, height
  and `out` are updated from the smaller ones' members alone. So a cycle
  grown one edge at a time costs O(1) per edge (`test/review3_perf.stag`,
  flower), not a search of the whole cycle each time.
- A merge changes the meaning of the members computed as if not on the
  cycle: those off the stack are forced to rerun, and a verification that
  reaches a read of a member of the verifier's cycle, without the verifier
  having been computed as on it, recomputes it (`test/review3_cycles.stag`).
- A component is split (Tarjan over its members, with running members'
  new reads) when an edge within it was dropped: by a member's commit, an
  abort or a restart (which drop uncommitted reads). While a member is on
  the stack the split waits (`Component.needs_split`), so removing many
  edges of a large cycle in one stabilization costs one Tarjan, not one
  each (`test/review3_perf.stag`, ring chords). It happens when the last
  member leaves the stack, or earlier when a read is about to rely on the
  component being a cycle (`Scheduler.settle_read`): an answer `Cycle` is
  never given on a stale component. Necessity is per component, compared
  before and after (`reassign`): the old component's support counted edges
  in from outside it; each new one's support is recounted, and only one
  whose necessity changed is linked (`became_necessary`) or dropped.
  Members whose computation was answered
  `Cycle` run again (one still running reruns once done: `become_clean`).
- A bind calls its function only when its left-hand side changed since it
  made its right-hand side (as Incremental's `lhs_change`): a forced rerun
  re-reads the right-hand side it has. Calling it again would make a new
  right-hand side, which could close the cycle again, forever
  (`test/review3_bind_livelock.stag`).
- Members share a height, so a recomputing cycle never raises heights along
  its back edges: heights stay bounded.

An exception escaping a body becomes `Error e` for that node only. A raising
cutoff becomes `Error` for its node.

### Robustness

- **Exceptions escaping a stabilization.** These are a raising `Var.set`
  callback in the queue (such as a replaced body's free), a raising frame
  copy at a checkpoint, or a raising undo or free when a scan restarts.
  The stabilization aborts and is left paused but consistent, as when it
  runs out of fuel, so the next `stabilize` finishes it (and `cancel`
  abandons it). On-update handlers', releases' and `on_release`s'
  exceptions are raised once the stabilization has finished. The computations on the
  stack are abandoned (`abandon_stack`, shared with cancellation, below).
  Each drops its uncommitted reads, and owes a rerun from the read it
  started from at most (`Computed.owed`). Abandoning always completes: a
  snapshot whose copy raises (taken of a computation abandoned at a poll)
  is just not taken, and the first exception (the one that aborted the
  stabilization, or for `cancel` the copy's) is raised once the stack is
  abandoned. While the stack unwinds, the scheduler still counts as busy.
  A snapshot's copy or free cannot start another stabilization of that
  state, and a nested cancellation is covered by the same abandonment.
  A frame scan's emit copies its frame (its next restart
  point) before anything changes, so a copy that raises ends the epoch
  with that `Error`, undone like any failed epoch.
- **Progress across abandons.** An abandoned computation suspended at a
  poll is snapshotted first (if its mode allows). Its snapshots are all
  of this computation (`R.start` dropped those after where it started), so
  its reads up to its last snapshot are kept as `Computed.tentative`, with
  the stamp it started at. The next verification walks those reads instead
  of the committed ones, each checked against that stamp; if none changed,
  it resumes from the snapshot. So repeated cancellations (a time budget of
  fuel slices) don't lose progress (`test/review8_starve.stag`). The
  tentative reads are never edges: nothing links them until the resumed
  computation commits. So the verification accepts only tentative reads
  already up to date: one that is pending (to be brought up to date) or on
  the stack resumes the computation before it, which reads it again as it
  runs, recording the edge before waiting on it. Waiting on a non-edge
  would let a cycle found through it merge components the edges don't
  join (sweep seeds 764 of review5 and B 8176 of review6). Reads before the one the abandoned computation
  started from are checked against its start stamp too, not against
  `recomputed_at`: the walk that started it verified them unchanged up to
  then, and checking against `recomputed_at` would refuse every resume
  after the input that triggered the recomputation changed (so a chain of
  budgeted slices never finished). This applies to first computations as
  well (only adaptive nodes snapshot when abandoned: an expert node
  resumes from its own checkpoints only). An abandoned computation, and one
  that finishes while its node isn't necessary, are also queued for
  release (`queue_release`, as a node made unnecessary is): the
  computation that needed it may be abandoned before it commits (so
  before the node becomes necessary), and then the node may never be
  needed again. If it isn't
  necessary when a stabilization next completes, it is released, freeing
  its snapshots (and undoing a scan's interrupted epoch); until then its
  progress is kept for resumption.
- **Body contract: bodies may run again.** Any body can be restarted from
  its start or a checkpoint (a cancel, an exception, a cycle forming or
  breaking around it, a forced rerun), so it must be deterministic in what
  it reads and must not have effects that a restart doesn't undo: no
  global counters, logging or writes to shared state except through a
  scan's undo log (`Incr.Trail`). Effects go in observers' handlers,
  which run once per finished stabilization.
- **Scans restart like any body.** A scan's start is its epoch's: its
  state after the last epoch that emitted. For `Signal.scan` that is the
  state value, from which each epoch's body is made (by `S.copy`: cheap
  for a persistent or `Shared.t` state). For `Signal.scan_frame` it is a
  copy of the frame taken when the epoch emitted (`scan_runner`'s `base`),
  so one frame copy per epoch: O(|frame|) each. An epoch that is
  abandoned, fails (an exception, or a read of a node in error), waits on
  a cycle, or must run again restarts from there; its partial reads are
  dropped like any computation's, and every emission is computed from one
  consistent set of inputs. A failed epoch caches `Error` and keeps its
  reads, so the scan recovers when they change (like a `map`).
- **Continue and redo.** A computation starts for a `Restart.t`: `Continue`
  (a read changed, or the last computation was abandoned) or `Redo` (the
  last computation's result is invalid though no read changed: a cycle
  formed or broke around it, or it was forced). Only scans distinguish
  them: a redo replaces the last epoch's output, starting from the state
  before it (kept as `prev`), rather than running another epoch, so cycle
  events don't add state transitions (`test/review8_forced_epoch.stag`).
  `Computed.forced` is the only force flag: it runs without verifying, from
  the start, as a redo.
- **Frees outside steps.** A scan's superseded states and frames are put
  in a trash list and freed at the next `start`, where a raising `free`
  changes nothing; freeing inside the step that emits could lose the
  output after the state had advanced (`test/review8_free_raises.stag`).
- An earlier design resumed a cut-off epoch in place, keeping its partial
  reads as a resume log. It needed the runner to report its position and a
  second start protocol, and its output could briefly mix old and new
  inputs; review 7 found four bugs in it (`test/review7_scan_*.stag`).
- **Fuel, polls and cancellation.** These are scheduler control. Nothing
  is cached as a node's `Error`, and no exception goes through bodies.
  - `stabilize_with_fuel` returns `Outcome.Done | Incomplete | Cancelled`.
    A unit of fuel is a verification step or a body's resume.
  - `Incr.poll ()` yields to the scheduler. It costs a unit and lets a
    slice pause (or be cancelled) inside a long body. It also counts as
    work towards an adaptive checkpoint, so a long body may be snapshotted
    at a poll.
  - `State.cancel` abandons the stabilization in progress: at once when
    paused, or after the running step when called from a body, cutoff or
    queued change (`in_slice`). Obsolete computations are discarded as
    above, keeping their progress up to their last snapshot. Values
    already committed are kept. The state is
    `Cancelled`: observers can't be read, and the next stabilization
    starts afresh with the changes queued since.
  - Effects happen only after commit. Handlers run when a stabilization
    finishes, for values changed since the last finished one
    (`committed_at`), including changes made by cancelled ones.
- **Handlers.** On-update handlers run after the stabilization ends. Each
  runs even if an earlier one raised, and the first exception is re-raised
  afterwards. `disallow_future_use` removes an observer's handlers.
- **Re-entrancy.** `stabilize` from inside a stabilization (a body, a
  cutoff, a queued change) or a handler raises.
- **Reading while paused.** `Observer.value` and `with_value` raise while a
  stabilization is paused or after one was cancelled, until one finishes.
- **Changes between stabilizations.** `Var.set` and the Expert edge changes
  are queued and applied at the start of the next stabilization. Each var is
  queued at most once, and applies its latest value.

### Scratch buffers

The graph traversals reuse growable arrays kept in `State_data.scratch`
(`became_necessary`'s component stack, `drop`'s
worklist, `commit`'s removed edges, Tarjan's stacks). They aren't allocated
per call. Stag's `region_`/`local` arrays can't grow, so a region-allocated
scratch buffer would need a size bound. A merge or split allocates its new
components and member arrays.

### Node footprint

A node pays only for what it uses:

- Its component is held inline (`Node_meta.own`). A cycle gets its own
  separately allocated `Component.t`, which carries `Cycle_data.t`
  (`busy_since`, `needs_split` and the `out` edge list). When a singleton
  joins a cycle, the merge promotes it to a fresh standalone component,
  because a node's own component never holds a cycle. When a split leaves
  a single member, that member's own component is reset (`Graph.reset_own`).
- Computation state (runner, read log, deps, verification stamps, Tarjan
  fields, checkpoints) lives in `Computed.t`, allocated by
  `Graph.set_runner`. Leaves have none: `Graph.deps`, `Graph.reads` and
  `Graph.new_reads` return shared empty arrays for them (and for a node not
  running, `new_reads`). These accessors are only for reading: every
  write, and anything that grows an array, goes through
  `Graph.computed_exn` (Stag's `read_only` is deep, so it can't mark just
  the array).
- Observer entries are allocated with the first observer.
- Until it is registered, a node's component is the state's `unregistered`
  placeholder (members: none).

Words per node, counting block headers and arrays' spare capacity
(`test/footprint.stag`, `Debug.words`; "before" is the first measurement,
"by length" the one counting arrays by length, before `Array.capacity`):

| node | before | by length | now |
|---|---|---|---|
| unobserved var | 66 | 36 | 39 |
| var read by three nodes | 72 | 42 | 47 |
| map | 70 | 64 | 83 |
| map2 | 73 | 67 | 83 |
| node reading two | 73 | 67 | 83 |

The rise for computed nodes is mostly arrays' spare capacity, now visible,
plus the restart fields (`forced`, `tentative`, `started_at`, `at_poll`).
A computed node's `new_reads` exists only while it runs: it is taken from
the state's pool of read logs (`Scratch.logs`) by its first read and given
back at commit or abandonment; its committed `reads` keep the capacity the
log grew to. Trimming arrays to their length at commit would save the
spare capacity at the cost of a copy.

A computed node still has two arrays (ordered read log, distinct deps)
and four Tarjan fields. Moving the Tarjan fields to scratch arrays, and storing a static node's single dependency inline,
would save more.

### Pure nodes and captured data

A coroutine frame owns its captures. A body must not free, return, yield
or store elsewhere a capture whose type has a non-trivial `Free`: it hands
out a `copy` instead. This is a convention; the compiler doesn't check
ownership statically. The runners free a frame exactly once: replacing it
(`replace`: copy first, then free the old frame, and the new one is in
place even if freeing raises), evicting a snapshot (unreachable before it
is freed), or disposing of the runner (its frame, its snapshots and its
template body).

A body's captured data is part of its frame, and Stag's ownership semantics
copy it with the frame: a captured array is owned by the closure, and
`Copy` deep-copies it. A fresh run copies the initial frame, and a restore
copies a checkpoint's. A body must be pure: what it computes depends only on
what it reads through Incr and on its captured data, which must not be
mutated behind its back. Data shared with the outside, or too large to copy
per checkpoint, is captured through `Shared.t`, whose copy aliases. Fresh
runs and restores then agree, and a snapshot costs a pointer, so
`max_checkpoint_frame_bytes` bounds its cost
(`test/review2_checkpoint.stag`). Sharing automatically (or accounting the
deep size of a copy) would need compiler support, as a frame's `Copy` is
opaque to the library.

### Node lifetime

The state keeps reachable only what its observers need, plus its own
transient lists (`Debug.retained_nodes`, `test/lifetime.stag`): an
unnecessary node is referenced only by user handles (and its own
dependents), so it is garbage once those go, with no weak references or
finalizers. A bind's old right-hand sides, unobserved nodes and the nodes
of a disallowed observer are not retained across 10,000 bind changes.
A node made unnecessary frees its snapshots (and tentative reads) at the
end of the stabilization if it still is (`RUNNER.release`): needed again,
it recomputes from its start. A scan keeps its state. Frames' `Free` runs
only through `replace_body` and release: a node that becomes garbage with
a frame owning a resource leaks it, as Stag has no finalizers.

`Memo.t` (`sink/memo.stagi`) is the keyed-query layer: one node per key
(by `Ord`), so bodies get stable identities by key rather than from
global counters. An entry is kept while necessary, or while among the
`Config.warm` most recently idle: unnecessary entries are in a recency
list fed by `get` (a made or got entry that is unnecessary) and by the
scheduler's release step (`Computed.on_release`, run by
`Scheduler.release_unneeded` for a node still unnecessary at the end of a
completed stabilization). Entries are dropped only then
(`Scheduler.after_release`), from the list's head, so trimming never
looks at necessary entries (one that became necessary again leaves the
list when reached) and costs O(log n) per dropped entry. An entry got
since the last completed stabilization isn't dropped (it goes to the
list's end): a handle got between stabilizations, or in one that was
cancelled, keeps its node into the next (`test/memo.stag`).

### Testing bodies

`Config.replay_every` (0: off) restarts a body from its start at every
`n`th suspension, at most once per computation, as a cancel, an
exception or a cycle can: a body keeping the contract (`incr.stagi`, at
`node_with_options`) gives the same results, one with effects shows them
(`test/replay.stag`).

Neither the library nor its tests use `Stag.Code.run`: the test stanzas
have no `(runtime_codegen)`, so the compiled build rejects any use. A
staged `GRAPH` must keep its dynamic and compile-time-staged forms free
of it (for the JS bootstrap); only the run-time-staged form may need it,
in its own library.

### Performance profile

`bench/` holds fixed benchmarks, measured in instructions (callgrind).
Instructions, by commit:

| bench | a0cd889 (milestone 1) | a4a603d | 6861a8e | this |
|---|---|---|---|---|
| chain | 20.60G | 21.21G | 21.63G | 21.49G |
| fan   |  9.89G | 10.20G | 10.44G | 10.39G |
| bind  | 22.99G | 24.14G | 24.61G | 24.40G |

From milestone 1 to round 9, about 5-7% more: per read and per step,
the reader-token checks (`Running.reader`, `is_running`), saving the
innermost step in `Running.step`, and `replay_now` (now skipped when
`replay_every` is 0). These are a few loads each; their cost is the
calls. About 60% of all instructions are the compiled runtime's per-call
work (`stag_rt_shadow_push_frame`: header validation, zeroing the frame,
indexing each slot; its memset; block-header validation): about 200k
instructions per recomputed map, of which the scheduler's own logic is a
small part. Inlining by hand doesn't help (a bigger function has a bigger
frame, which costs per word): the fix is in the compiler (smaller frames,
no per-call validation in optimized builds, inlining small functions).

### Known gaps

- **Abandonment invalidates globally.** `abandon_stack` bumps `stale_at`
  and `verify_epoch`, so nodes checked earlier in the abandoned
  stabilization are verified again: a cancel costs more than the work it
  abandons. Dropping the bump looked sound, since no committed value
  changes, but the two-state review6 sweep then found a paused clean node
  with a wrong value (seed 8075). Some check during abandoned work
  evidently relies on it. Narrowing it needs that dependency found first.

`compiler-gaps.md` lists the compiler's.

### Differences from Jane Street Incremental

- Components instead of nodes for heights and necessity, to support cycles
  (Incremental rejects them). With no cycles, every component is a single
  node and the algorithms are Incremental's.
- As in Incremental, a change marks parents stale and a cut-off change
  stops (`test/review2_perf.stag`: a cut-off change below a chain of 10000
  maps costs 7 operations). Bodies pull dependencies dynamically, possibly
  above their own height, so a read of a `Clean` node above the frontier
  verifies it through its read log instead of trusting it (Incremental
  instead raises the reader's height and recomputes it later).
- Unnecessary nodes can be pulled and verified within a stabilization (a
  body's new read), so up-to-dateness of unnecessary nodes uses
  `verify_epoch`.
- Operation counts (`Stats.ops`) are kept for the scaling tests
  (`test/review2_perf.stag`): chain, fan-out, fan-in, re-observation,
  observer churn, dropped shared dependencies, handlers and checkpoints
  are checked linear at n and 2n, and run at n = 10k.

### Adaptive checkpointing

A node's `Checkpoint_mode.t` says where a recomputation may resume:
`Off` (always from the start: no snapshots, and `checkpoint ()` is a
no-op), `Explicit` (at the body's `checkpoint ()` calls) or `Adaptive`
(those and automatic ones). `node` defaults to `Adaptive`, `Expert.node`
to `Explicit`: its body may have effects that a resume wouldn't replay, and
its author's `checkpoint ()` asserts that resuming there is safe. Other
modes go through `node_with_options`.

A runner keeps up to `max_checkpoints_per_node` snapshots, each a copy of
the frame; past the cap, the oldest is evicted (a ring: evictions are O(1),
compacting once half the slots are evicted), and a cap of 0 keeps none and
never suspends a body to take one. An automatic snapshot is taken at a
`Need` once `min_checkpoint_work` reads have been done since the last one,
and only if the frame is at most `max_checkpoint_frame_bytes`.

Each snapshot is labelled with the index of the dependency read that follows
it. When the node is recomputed because its dependency number `k` changed, it
resumes from the latest snapshot whose index is ≤ `k`, after replaying the
reads before it into the new read list. Snapshots taken after that point are
dropped (`test/checkpoint.stag`: modes, eviction).

The differential test (`test/differential.stag`) builds random formula graphs
with branches, loops over a dynamic number of reads, and errors. It checks
every observed value against evaluating the formulas from scratch, with and
without checkpointing.

## Deviations, and why

1. **No labelled or optional arguments.** Stag has neither. Optional
   arguments became `*_with_<argument>` variants or records:
   - `?cutoff` became `map_with_cutoff`, `map2_with_cutoff`,
     `bind_with_cutoff`, `Signal.scan_with_cutoff`, `Var.create_with_cutoff`
     and `Expert.Node.create_with_cutoff`.
   - `node ?checkpoint` became `node_with_options` with `Node_options.t`
     (`{cutoff; checkpoint : Checkpoint_mode.t}`).
   - `State.create ?config` became `State.create_with_config` with the
     record `Config.t` (`{min_checkpoint_work; max_checkpoint_frame_bytes;
     max_checkpoints_per_node}`, `Config.default` to update).
   - `~start`, `~to_` and `~init` are positional.
2. **No polymorphic equality.** `Cutoff.poly_equal` became
   `Cutoff.equal {E : Eq}`. There are also `Cutoff.of_equal f`, `never` and
   `always`.
3. **No mutable record fields.** Metadata fields are stored through
   `ptr[Node_meta.t]` (`m.*.height <- h`). The metadata is the first field of
   `Node_cell.t['a]`, and `Ptr.at cell (.meta)` gives the untyped view the
   scheduler works on.
4. **`Incr.t['a]` is a record `{cell : ptr[Node_cell.t['a]]}` with an
   aliasing `Copy`**, not a raw pointer. A raw `ptr` has no `Copy`, so any
   body capturing a dependency would lose checkpointing. Copying a handle
   gives the same node. `Var.t` and `Signal.emitter` follow the same pattern.
5. **The `RUNNER` interface is flat**, one package per node, instead of a
   frame package plus a shared `RUNNER_OPS` vtable. A nested package typed
   `with type k = k` didn't type-check when this was written. That's fixed on
   stag `fix/incr-prereqs`, but the interface stays flat: bodies are
   monomorphised per call site, so a shared vtable would save one word per
   node and add an indirection.
6. **`read_with n f` instead of `read_local`.** It applies
   `f : 'a @ local read_only -> 'b` to the node's value in place, before the
   body's next suspension, and returns `f`'s result. A local pointer into
   the cache can't be held in a copyable frame across later reads, and a
   handle-like borrow could be kept and read later, untracked. The modes
   make the lend structural: `f` can neither mutate the value nor let it
   escape. The closure is captured through `Shared.t` (closures have no
   automatic `Copy`), so the frame stays copyable. Observer `with_value` and
   expert `Dependency.with_value`/`on_change` lend `read_only` too. Cutoffs
   stay `'a @ local` (writable), because `Cutoff.equal {E : Eq}` calls the
   prelude's `Eq.equal`, which takes writable arguments
   (`compiler-gaps.md` H).
7. **`read` is a coroutine literal**, not a hand-written state machine. It
   is `await` (which loops on `Need`/`Poisoned`) followed by reading the
   cache. With `compiler-gaps.md` D fixed, a hand-written `Coroutine` would
   also be copyable, but the literal is simpler and costs the same.
8. **Resume argument is `unit`.** A body learns how its `Need` was answered
   from the graph: the needed node still on the stack, or in the reader's
   component, means a cycle (see "Reads and cycles").
9. **Errors.** `Value.t = Value | Error of exn | Cycle`. A cycle raises
   `Graph.Cycle_error` to readers and to `Observer.value_exn` (exceptions
   can't carry `'a`). `Observer.on_update_exn` runs after stabilization.
10. **Signal, not Stream.** incr.md's `Stream.stateful` (a persistent
    operator needing only `Free` of its frame) becomes two latest-value
    scans, not delta streams (dependents see only the latest output; the
    delta/relation layer is future work). Both need `Copy`: an epoch can
    be restarted (see "Robustness"), and that needs its starting state.
    - `Signal.scan st init epoch`, with `{S : Copy with type t = 's}` and
      `epoch : 's -> (unit =[Req.t]=> 's * 'd)['k]`: explicit state. Each
      epoch's body is made from a copy of the state and returns the next
      state and its output. The state before the last epoch is kept, so a
      restart or a redo copies nothing big when the state is persistent or
      shared through a `Trail`.
    - `Signal.scan_frame st make`, with `make : emitter['d] -> (unit
      =[Req.t]=> never)['k]`: the state is the coroutine's frame, which
      `yield_from`s `Signal.emit e d` to end each epoch. One frame copy per
      epoch (its restart point), O(|frame|): for small state, where a
      coroutine reads more naturally than a fold.
    An emitter is not a write capability: `emit` checks it runs in the
    operator the emitter was given to (raising otherwise), puts `d` in the
    emitter's slot and yields `Req.Emit`. incr.md's `emit_type :
    Stag.Type.t` argument isn't needed: the cell is typed by `'d`.
    `Signal.scan_with_trail`/`scan_frame_with_trail` (and their
    `_and_cutoff` forms) are the same for a scan keeping large mutable
    state in `Shared.t` (which copies in O(1)): its epochs `Trail.push` how
    to undo each change. The trail is the runner's, and only its scan's
    body may push to it (`push` raises `Outside_computation` outside a
    step of its owner). A scan's restart points (`Restart_points`: the
    state or frame after the last epoch that emitted and the one before it)
    and each snapshot record the trail's mark when taken; every restart
    rewinds to its restart point's or snapshot's mark, and entries older
    than the oldest restart point are forgotten: a rewind past them, or
    past the end, is an internal error, not clamped. A rewind always
    reaches its mark: an undo that raises is removed first, the rest still
    run, and the first exception is raised after.
    Runs are grouped in attempts (`Restart_points.Mark` carries one): an
    attempt ends when its epoch emits or is abandoned, or the current point
    switches. A fresh restart ends the attempt before rewinding the trail.
    Even if an undo raises, the next run cannot restore a snapshot whose
    mark lies past the new end of the trail. The frame's point id records
    whether it is still an untouched build of the current point. `Runners.Scan_core`
    is the runner logic both forms share, parameterised by how a frame is
    built from a point and whether an emit leaves the frame at the point.
    An epoch that ends without emitting (it raised, or was answered Cycle)
    rewinds its trail at once. If an undo raises, an existing epoch error
    takes precedence. Otherwise the undo exception becomes the scan's
    `Error`. Releasing an unnecessary scan also rewinds its trail and drops
    its snapshots. It keeps a frame already at the restart point or builds
    one at the next start. Only undos and frees run at release.
    Release does its bookkeeping before
    any user code, so an undo or free raising can't leave a stale
    snapshot. So after a completed stabilization, the shared state is
    that of the epoch the scan's restart point is after: its last emitted
    one, or, while a cycle formed around it has the scan redo that epoch,
    the one before (so while the scan is `Cycle` that epoch's effects are
    undone too). This excludes a cancelled or paused (incomplete)
    stabilization: an epoch it interrupted keeps all its effects until it
    resumes (rewinding to the snapshot it resumes from) or its scan is
    released. The sweeps check this exactly: each epoch logs its count by
    epoch number, and after every completed stabilization a scan's shared
    total is the count logged for its current restart point
    (`Debug.scan_point`).
    The deviations from incr.md, so: a frame scan's frame needs `Copy`
    (not only `Free`), as its restart point is a copy of it; and the
    explicit-state scan is new, for state too big to copy per epoch.
11. **Clock** times are `int`s. `Clock.at` and `step_function` are maps of
    the clock's variable with a cutoff, so only nodes whose side of the
    deadline (or whose step) changes propagate. There is no timer wheel.
12. **Expert.** `Expert.Node.create f` is a static node over manual
    `Dependency`s (`add_dependency`/`remove_dependency`/`make_stale`/
    `set_cutoff`). A dependency belongs to one node; its value can only be
    read by that node's computation once the edge is in effect (else it
    raises), since nothing else keeps it up to date. Edges are an indexed
    set (O(1) removal). incr.md's `swap_runner` (any node, any runner) is
    `Expert.Replaceable`: `replace_body r body` replaces the body of a node
    created replaceable, building the runner for that node internally (so
    it can't write another node's cache or replace a variable), and
    disposes of the old runner's frame and checkpoints. `req` and
    `Reader.t` are abstract.
13. **Interfaces.** `incr.stagi` seals the public API. Its frames are
    `(a =[Req.t]=> r)[_ : Copy]`, so bodies holding them stay checkpointable
    (`test/interface.stag`). Internals are hidden: the state, var, observer,
    clock, emitter and expert types are abstract, and `Debug` exposes the
    invariant checker and `is_necessary` for tests.
14. **`bind_with_cutoff cutoff`** adds a cutoff on a bind's result. The bind's
    right-hand side node is kept in its runner's frame (`Bind_frame`), and
    its dependencies are derived from what it read.
15. **`Scope`** is `top`, `current` (the running computation) and
    `is_necessary`. Nodes made by a `bind`'s right-hand side are dropped when
    the bind stops reading them, through ordinary necessity tracking. There's
    no separate scope invalidation.
16. **Graph ownership is checked at run time, not branded by types.**
    incr.md makes `Incr.Make ()` generative, so nodes of different graphs
    have different types. Stag has no generative functors, and functor
    applications are expanded at compile time, so a graph per run-time call
    (one per seed of a randomised test) can't be a functor application
    (`compiler-gaps.md` K). Instead `State.t` stays first class, each state
    has a unique id, and every edge is checked where it is made
    (`Scheduler.handle_need`, which every `Need` of every runner goes
    through, including a persistent operator's pending one on its next
    run): one to another state's node ends the computation with
    `Usage_error.Foreign_state`. `map2`/`both` and
    `Expert.Node.add_dependency` raise it at once. Reads name their reader:
    a body is resumed with its node's `Reader.t` and reads as
    `yield_from (read n) r`. A read (and a poll, checkpoint or emit)
    checks that the reader's node runs the innermost step
    (`Running.innermost`, saved and restored by `Running.step`, and to be
    per thread; else `Usage_error.Outside_computation`, also for a reader
    smuggled out of its body, or into the body of a node of another state
    that its body stabilizes) and that `n` is of its
    state (else `Foreign_state`): `test/ownership.stag`,
    `test/review5_ownership.stag`. There is no global stack of running
    nodes; the state id counter and the innermost step are the only
    state shared by all graphs. Branding with a
    generative `Make ()` (zero run-time cost, mixed graphs a type error) is
    future work, once Stag has generative functors.
17. **`req` and `Reader.t` are abstract** in `incr.stagi`: a body can
    yield only through the library's reads, polls, checkpoints and emits,
    and can't forge a reader.
18. **Misuses raise `Usage_error.Raised` with a `Usage_error.t`**, not
    `Failure` strings: reads across states or outside a body, stabilizing
    during a stabilization, observer misuse, `Clock` going backwards,
    emitting outside the operator, Expert dependency misuse. A read misuse
    ends the reading computation with that error as its value. `Failure`
    remains only for internal errors.
19. **`stabilize_with_fuel` returns `State.Outcome.t`** (`Done |
    Incomplete | Cancelled`) instead of `` [`Done | `Incomplete] ``: a
    third case, and the project's convention of a type `t` in a module.
    Cancellation (`State.cancel`) and `Incr.poll` are additions, not in
    incr.md (see Robustness).

## Out of scope (future)

- `Incr_map` (diff-based maps) and the SQL layer from incr.md.
- Fused code generation of static subgraphs (`Stag.Code.run`).
- A timer wheel for `Clock`, and freeing nodes nothing can reach anymore
  (they are kept, unnecessary, until the state dies).
