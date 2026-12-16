# Incr: design and deviations from `stag/docs/incr.md`

Incr implements the `S` signature of `stag/docs/incr.md`: State, Var,
Observer, `read`/`read_local`/`read_result`/`checkpoint`, `node`, `map`/
`map2`/`both`/`bind`, Cutoff, Scope, Clock, Stream and Expert. It is built on
stag's resumable coroutines. This file records where the implementation
differs from that document, and why.

## Structure (library `sink`)

| File | Contents |
|---|---|
| `graph.stag` | Shared types: `Node_meta` (per-node metadata), `Node_cell` (metadata and typed cache in one block), `Node_value`, `Req`, `Run`, `Start`, `Answer`, the `RUNNER` existential, `State_data`, `Config`, `Stats`, `Cycle_error`. |
| `recompute_heap` | A binary min-heap of nodes by height, with each node's index stored in its metadata (`.stagi`). |
| `scheduler` | Stabilization: the heap, a stack of suspended computations, necessity counts, dynamic-dependency diffing, height adjustment, cycle detection, fuel, and the decision when to checkpoint (`.stagi`). |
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

Each computation logs its reads in order, repeats included, in `reads`. The
index of a read locates checkpoints and the first dependency that changed.
`deps` holds the distinct nodes it read. When a computation finishes,
`commit` diffs the new `deps` with the old ones, using marks rather than
counts.

`parents` holds the necessary nodes whose `deps` contain this one, and it's
kept exact. A node is necessary when it is observed or has a parent. That is
derived, not a count kept in sync by hand. When a node loses an observer or a
parent, `lost_support` searches up its parents for an observed node. In an
acyclic graph, every ancestor without parents is observed, so the search
follows one path. A cycle that nothing observed reaches anymore is dropped as
a whole, so a cycle can't keep itself necessary.

### Invariants

They're written down on `Graph.Node_meta`. In short:
- A necessary `Stale` node is in the heap, and none of its parents is
  `Clean`.
- The `Verifying` and `Running` nodes are exactly those on the stack.
- An unnecessary node has no parents and isn't in the heap.

`mark_stale`, `became_necessary` and `drop` are the only functions that move
nodes between these states. `Incr.Debug.invariant_violations` checks
everything above, plus each node's height against its dependencies, and its
`deps` against its dependencies' `parents`. The differential tests run it
after every stabilization and between fuel slices.

### Reads and cycles

Reading a node that isn't up to date yields `Need m`. The scheduler brings
`m` up to date first (running other bodies if it must) and resumes the reader.
The reader learns how it was answered from the graph itself: if `m` is still
on the stack, it is waiting on the reader, which is a cycle
(`Scheduler.answer`). There's no side channel. A node already up to date is
read without yielding.

If a dependency is on a cycle (or its value is `Cycle`), `read` and
`read_local` yield `Poisoned m`. A body node then becomes `Cycle`. A stream
operator stays suspended on `m`, and carries on, state intact, once `m`
recovers. `read_result` returns `Value.Cycle` instead. An exception escaping a
body becomes `Error e` for that node only. A raising cutoff becomes `Error`
for its node.

### Robustness

- **Exceptions escaping a stabilization.** These are a raising `Var.set`
  callback in the queue, or an on-update handler. The stabilization aborts:
  the computations on the stack are reset to restart from their start, and
  the state is left paused but consistent, so the next `stabilize` finishes
  it.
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

The graph traversals (`mark_stale`, height propagation, `became_necessary`,
`lost_support`, `commit`) reuse growable arrays kept in `State_data.scratch`.
They aren't allocated per call. Stag's `region_`/`local` arrays can't grow,
so a region-allocated scratch buffer would need a size bound.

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
   gives the same node. `Var.t`, `Borrow.t` and `Stream.emitter` follow the
   same pattern.
5. **The `RUNNER` interface is flat**, one package per node, instead of a
   frame package plus a shared `RUNNER_OPS` vtable. A nested package typed
   `with type k = k` didn't type-check when this was written. That's fixed on
   stag `fix/incr-prereqs`, but the interface stays flat: bodies are
   monomorphised per call site, so a shared vtable would save one word per
   node and add an indirection.
6. **`read_local` returns a `Borrow.t['a]`** (the handle), with
   `Borrow.with_value b f` lending `'a @ local` to `f`, instead of a
   `ptr['a] @ local read_only`. A local pointer into the cache can't be held
   in a copyable frame across later reads. This form is copyable, and makes
   the no-escape rule structural.
7. **`read` is a coroutine literal**, not a hand-written state machine. It
   is `await` (which loops on `Need`/`Poisoned`) followed by reading the
   cache. With `compiler-gaps.md` D fixed, a hand-written `Coroutine` would
   also be copyable, but the literal is simpler and costs the same.
8. **Resume argument is `unit`.** A body learns how its `Need` was answered
   from the graph: the needed node still on the stack means a cycle (see
   "Reads and cycles").
9. **Errors.** `Value.t = Value | Error of exn | Cycle`. A cycle raises
   `Graph.Cycle_error` to readers and to `Observer.value_exn` (exceptions
   can't carry `'a`). `Observer.on_update_exn` runs after stabilization.
10. **Stream.** `Stream.stateful st make` takes `make : emitter['d] ->
    (unit =[Req.t]=> never)['k]`. The operator `yield_from`s
    `Stream.emit e d`, which ends the epoch. It is resumed when what it waits
    on changes. It needs `Free`, not `Copy`, of its frame: operators are
    never checkpointed, because their state is the point. The
    `emit_type : Stag.Type.t` argument of incr.md isn't needed: the cell is
    typed by `'d`.
11. **Clock** times are `int`s. `Clock.at` and `step_function` are maps of
    the clock's variable with a cutoff, so only nodes whose side of the
    deadline (or whose step) changes propagate. There is no timer wheel.
12. **Expert.** `Expert.Node.create f` is a static node over manual
    `Dependency`s (`add_dependency`/`remove_dependency`/`make_stale`/
    `set_cutoff`), and `Expert.Node.swap_runner` replaces any node's runner
    at the start of the next stabilization. `Expert.Node.body_runner` builds
    one from a body.
13. **Interfaces.** `incr.stagi` seals the public API. Its frames are
    `(a =[Req.t]=> r)[_ : Copy]`, so bodies holding them stay checkpointable
    (`test/interface.stag`). Internals are hidden: the state, var, observer,
    clock, emitter and expert types are abstract, and `Debug` exposes the
    invariant checker and `is_necessary` for tests. `handle.stag` has no
    `.stagi` yet, because sealing it crashes the compiler
    (`compiler-gaps.md` E).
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
