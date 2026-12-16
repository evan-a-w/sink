# Incr: design and deviations from `stag/docs/incr.md`

Incr implements the `S` signature of `stag/docs/incr.md`: State, Var,
Observer, `read`/`read_with`/`read_result`/`checkpoint`, `node`, `map`/
`map2`/`both`/`bind`, Cutoff, Scope, Clock, Signal (incr.md's Stream) and Expert. It is built on
stag's resumable coroutines. This file records where the implementation
differs from that document, and why.

## Structure (library `sink`)

| File | Contents |
|---|---|
| `graph.stag` | Shared types: `Node_meta` (per-node metadata), `Node_cell` (metadata and typed cache in one block), `Component`, `Dep`/`Parent` (indexed edges), `Node_value`, `Req`, `Run`, `Start`, `Answer`, the `RUNNER` existential, `State_data`, `Config`, `Stats`, `Handler`, `Violation`, `Cycle_error`. |
| `recompute_heap` | The recompute heap: necessary stale nodes in buckets indexed by height, each node knowing its position (`.stagi`). |
| `scheduler` | Stabilization: the stack of suspended computations, components (cycles), reference-counted necessity, dependency diffing, the adjust-heights heap, fuel, checkpoint decisions, and the invariant oracle (`.stagi`). |
| `handle` | `Incr.t['a]`, a nominal one-word handle with an aliasing `Copy`, plus the cell helpers (`.stagi`). |
| `runners` | Runners for body, static (`map`/`map2`/expert), bind and stream nodes, with checkpoints and rollback (`.stagi`). |
| `incr` | The public API. |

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
  order. As the component graph is acyclic, a height above the number of
  nodes means an undetected cycle: like Incremental's `max_height_allowed`,
  it raises an internal error (none can happen; see "Logical time").
- **Handlers.** A node with observers goes in the state's `changed` list when
  its value changes (or an observer of it gets a handler), and only those
  nodes' handlers run at the end of a stabilization.

### Invariants

They're written on `Graph.Node_meta`. In short:
- A necessary `Stale` node off the stack is in the heap, and none of its
  necessary parents is `Clean`.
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
  verification alike.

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
- the observer lists with the counts.
When the state is *settled* (a stabilization finished and nothing changed
since: no `Var.set`, observer change or queued edit), every necessary node
must also be `Clean` and nothing may be pending. `Idle` alone doesn't imply
that, as observers can be added between stabilizations. The differential
tests run the oracle after every stabilization and between fuel slices.

### Logical time

`changed_at`, `recomputed_at` and `verified_at` are stamps from one counter,
not stabilization numbers, so a node recomputed twice in one stabilization
(after a cycle is broken, or an abort) is ordered correctly against what read
it. An unnecessary node isn't tracked by staleness, so it is known up to
date only if verified at the state's `verify_epoch`, which moves at the
start of a stabilization and whenever nodes may have become out of date
within one (a component split, an abort). This also rules out undetected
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
  becomes `Cycle`, and a stream operator stays suspended on `m`, state
  intact, until `m` recovers.
- `read_result` catches only cycles the reader isn't part of: a dependency
  whose value is `Cycle` gives `Value.Cycle`, but a cycle through the reader
  poisons it like `read`.
- A component is split (Tarjan over its members, with running members'
  new reads) when a member's commit drops an edge within it, and once its
  last member leaves the stack (an abort or a restore may have dropped
  reads). Members whose computation was answered `Cycle` run again (one
  still running reruns once done: `become_clean`), and `verify_epoch`
  moves. Splitting at the commit lets the remaining members see the broken
  cycle at once, rather than being answered `Cycle` and rerun.
- Members share a height, so a recomputing cycle never raises heights along
  its back edges: heights stay bounded.

An exception escaping a body becomes `Error e` for that node only. A raising
cutoff becomes `Error` for its node.

### Robustness

- **Exceptions escaping a stabilization.** These are a raising `Var.set`
  callback in the queue, a raising frame copy at a checkpoint, or an
  on-update handler. The stabilization aborts and is left paused but
  consistent, so the next `stabilize` finishes it. Runners declare whether
  they can rewind (`RUNNER.rewinds`). A rewinding computation on the stack
  restarts from its start. A persistent operator (a stream) can't rewind:
  the reads it made in its epoch are committed, and it is resumed where it
  is suspended, keeping that read prefix. `force_recompute` means "must
  run": from the start for a rewinding runner, resumed for the others. It's
  never silently ignored.
- **Handlers.** On-update handlers run after the stabilization ends. Each
  runs even if an earlier one raised, and the first exception is re-raised
  afterwards. `disallow_future_use` removes an observer's handlers.
- **Re-entrancy.** `stabilize` from inside a computation or a handler
  raises.
- **Reading while paused.** `Observer.value` and `with_value` raise while a
  stabilization is paused.
- **Changes between stabilizations.** `Var.set` and the Expert edge changes
  are queued and applied at the start of the next stabilization. Each var is
  queued at most once, and applies its latest value.

### Scratch buffers

The graph traversals reuse growable arrays kept in `State_data.scratch`
(`mark_stale`'s worklist, `became_necessary`'s component stack, `drop`'s
worklist, `commit`'s removed edges, Tarjan's stacks). They aren't allocated
per call. Stag's `region_`/`local` arrays can't grow, so a region-allocated
scratch buffer would need a size bound. A merge or split allocates its new
components and member arrays.

### Pure nodes and captured data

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

### Differences from Jane Street Incremental

- Components instead of nodes for heights and necessity, to support cycles
  (Incremental rejects them). With no cycles, every component is a single
  node and the algorithms are Incremental's.
- Staleness is pushed eagerly to necessary ancestors (`mark_stale`), and
  nodes are verified by their read logs, since bodies pull dependencies
  dynamically. Incremental instead adds parents to the heap when a child
  changes.
- Unnecessary nodes can be pulled and verified within a stabilization (a
  body's new read), so up-to-dateness of unnecessary nodes uses
  `verify_epoch`.
- Operation counts (`Stats.ops`) are kept for the scaling tests
  (`test/review2_perf.stag`): chain, fan-out, fan-in, re-observation,
  observer churn, dropped shared dependencies, handlers and checkpoints
  are checked linear at n and 2n, and run at n = 10k.

### Adaptive checkpointing

A runner of a deterministic body (`node`) keeps up to
`max_checkpoints_per_node` snapshots, each a copy of the frame. A snapshot is
taken at a `Need` once `min_checkpoint_work` reads have been done since the
last one, and only if the frame is at most `max_checkpoint_frame_bytes`.

Each snapshot is labelled with the index of the dependency read that follows
it. When the node is recomputed because its dependency number `k` changed, it
resumes from the latest snapshot whose index is ≤ `k`, after replaying the
reads before it into the new read list. Snapshots taken after that point are
dropped. `Expert.node` checkpoints only at explicit `checkpoint ()` calls
(unless `Node_options.checkpoint` is set), because its body may have effects.

The differential test (`test/differential.stag`) builds random formula graphs
with branches, loops over a dynamic number of reads, and errors. It checks
every observed value against evaluating the formulas from scratch, with and
without checkpointing.

## Deviations, and why

1. **No labelled or optional arguments.** Stag has neither. Optional
   arguments became `*_with` variants or records:
   - `?cutoff` became `map_with`, `map2_with` and `Var.create_with`.
   - `node ?checkpoint` became `node_with` with `Node_options.t`.
   - `State.create ?config` became `State.create_with` with
     `Config.create min_work max_frame_bytes max_checkpoints`.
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
10. **Signal, not Stream.** incr.md's `Stream.stateful` is
    `Signal.scan st make`, with `make : emitter['d] -> (unit =[Req.t]=>
    never)['k]`: a latest-value scan, not a delta stream (dependents see
    only the latest output; the delta/relation layer is future work). The
    operator `yield_from`s `Signal.emit e d`, which ends the epoch. An
    emitter is not a write capability: `emit` checks it runs in the
    operator the emitter was given to (raising otherwise), puts `d` in the
    emitter's slot and yields `Req.Emit`, and the operator's runner takes
    the output from the slot and sets the cache. The operator is resumed
    when what it waits on changes. It needs `Free`, not `Copy`, of its
    frame: operators are never checkpointed, because their state is the
    point. The `emit_type : Stag.Type.t` argument of incr.md isn't needed:
    the cell is typed by `'d`.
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
    disposes of the old runner's frame and checkpoints. Runner and request
    constructors are still visible through `Req`/`Graph`, because making
    `req` abstract hits `compiler-gaps.md` G.
13. **Interfaces.** `incr.stagi` seals the public API. Its frames are
    `(a =[Req.t]=> r)[_ : Copy]`, so bodies holding them stay checkpointable
    (`test/interface.stag`). Internals are hidden: the state, var, observer,
    clock, emitter and expert types are abstract, and `Debug` exposes the
    invariant checker and `is_necessary` for tests.
14. **`bind_with cutoff`** adds a cutoff on a bind's result. The bind's
    right-hand side node is kept in its runner's frame (`Bind_frame`), and
    its dependencies are derived from what it read.
15. **`Scope`** is `top`, `current` (the running computation) and
    `is_necessary`. Nodes made by a `bind`'s right-hand side are dropped when
    the bind stops reading them, through ordinary necessity tracking. There's
    no separate scope invalidation.

## Out of scope (future)

- `Incr_map` (diff-based maps) and the SQL layer from incr.md.
- Fused code generation of static subgraphs (`Stag.Code.run`).
- A timer wheel for `Clock`, and freeing nodes nothing can reach anymore
  (they are kept, unnecessary, until the state dies).
