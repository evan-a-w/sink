# Staged / specialised graphs: agreed design decisions

Status: planned, not started (waits for the scheduler rework and the
`fix/incr-prereqs` compiler branch).

- One interface for every use: formulas are written once in a functor over a
  `GRAPH` signature (`module Sheet (G : GRAPH) = struct ... end`) and applied
  to
  - `G_dynamic`: the runtime `Incr` graph (fully dynamic, built at run time);
  - `G_staged`: a compile-time graph description, emitting fused code via a
    splice (`.~(let module S = Sheet (G_staged) in S.compile ())`), with build
    modes: incremental (cutoffs, change bits, optional checkpoints) and
    straight-line (no checkpoints, no cutoff bookkeeping);
  - hybrid: a fused static region installed into a dynamic graph with
    `Expert.swap_runner`.
- Bodies are written with a macro, `[%body ...]`, which expands one source
  into both a quote (for `G_staged`) and a compiled closure (for
  `G_dynamic`), so the dynamic side never needs `Stag.Code.run` per node and
  the two forms cannot drift apart.
- Recompute code is generated eagerly at compile time: one topologically
  ordered function guarded by change bits (correct for several inputs
  changing at once, one copy of the code), plus straight-line per-input entry
  points where the input's cone is small enough, calling shared region
  functions where cones merge (bounded code size).
- `GRAPH` keeps `bind` (and dynamic reads); in the staged version they fall
  back to dynamic nodes, but must be zero cost when unused: a graph that never
  uses them compiles to code with no trace of the dynamic machinery.
- Fusion relies on PR #139's direct resume dispatch: the fused region is one
  coroutine literal, so `yield_from` into user sub-coroutines resumes by type
  and inlines.
- Tests run the same `Sheet` functors through all modes and check observer
  output agrees (differential), plus code-shape tests showing straight-line
  output for bind-free graphs.
- Staging happens at either phase: at compile time (splice) or at run time
  (`Stag.Code.run`), through the same `GRAPH` interface. Run-time staging is
  what spreadsheets (formulas are data) and SQL (queries known at prepare
  time) need.

## Next round (agreed scope)

1. Node lifetime: free nodes that are unnecessary and unreachable from any
   handle (long-running LSP / spreadsheet / SQL server must not leak).
   Done: the state retains only needed nodes (`Debug.retained_nodes`), and
   unnecessary nodes free their snapshots (DESIGN.md "Node lifetime").
2. Run-time staging via `Code.run` alongside compile-time staging.
3. `Incr_map` / Z-set delta collections (SQL operators: filter, map, join,
   group_by, top_k, indexes; spreadsheet range aggregates in O(1)/O(log n)
   per edit instead of re-reading the range).
4. Keyed memoised queries, `Memo.Make (K)` (compiler/LSP query style),
   entries dropped when unnecessary. A first `Memo.t` (by `Ord`, a warm
   recency list of unnecessary entries fed by the scheduler's release
   step; pin by observing) is in; durability and
   per-family revisions remain.
5. Code sharing per formula shape (R1C1-relative) for spreadsheets: compile
   once per distinct shape, reuse across filled ranges.
6. Benchmarks per workload: LSP-like query graph, 100k-cell sheet with
   ranges, TPC-H-like incremental query.

## Adjustments from the design audit (astra, session 30c8398789d01fd4)

- Order: node lifetime, compiled workload baselines, and reference
  semantics for keyed / range / relational layers come before staging.
- SQL: `Stream.stateful` is a latest-value scan, not a delta stream. Build a
  separate clocked relation layer (DBSP/Feldera style): signed Z-set batches
  consolidated per transaction, exactly one committed step per epoch, empty
  batch for unchanged input, catch-up (snapshot + cursor replay or rebuild)
  after dormancy, rollback on abort; shared arrangements with compaction
  (differential/Materialize); never a node per row. Keep unique-key
  `Incr_map` patches separate from multisets. Test dL x R_old + L_new x dR,
  deletions, duplicates, late subscriptions, cancellation.
- Spreadsheet ranges: shared indexed aggregates (segment trees: O(log n) per
  point change; O(1) only for invertible ops with maintained totals).
- LSP: memo entries must not be dropped as soon as they are unnecessary.
  State-local query tables with stable (query family, interned key)
  identity, reserved before running recursive bodies, weak canonical
  handles, bounded warm-result LRU, explicit roots/pins. Salsa-style
  durability (per-durability last-write revisions, minimum transitive
  durability) for dormant verification. Field-level cutoffs
  (`map_with_cutoff ast Api.exports`) so whitespace edits refresh formatting
  but not typechecking. Cancellation as scheduler control; run effects after
  commit; discard obsolete request outputs.
- Staging: one typed structural plan shared by the macro and a runtime
  formula parser, with explicit slots, branches, observable boundaries and
  dynamic islands. Pure static regions emit ordinary let-bound code (direct
  resume alone does not erase scheduler effects). Keep lazy IF and error
  semantics. Batch edits topologically, sparse region worklists, cap cloned
  code bytes. `Code.run` once per parameterised shape/schema. Verify against
  LLVM output, hand-written baselines, JIT break-even, retained bytes/cell,
  churn plateau and p99 latency.

## Later: parallelism

Wanted eventually (parallel stabilisation of independent subgraphs, parallel
operators in SQL pipelines, parallel queries in an LSP). Until then, avoid
designs that would block it: no hidden global mutable state outside
`State.t`, per-node state reachable only through the scheduler, and
height-level / component structure that a parallel scheduler could exploit.
Done: the reader is an explicit token, not ambient state. Node bodies are
`(Reader.t =[req]=> 'a)` and reads `yield_from (read n) r`; the token
carries the running node, checked against the innermost running step
(`Running.innermost`, the one global to become per thread), and the
global `Running` stack is gone (the `[%body]` macro will hide the token).
Planned shape: replace `State.current` / shared scratch with task-local logs,
immutable revisions and deterministic single-writer publication; serialise
topology / SCC / effects; parallelise pure regions and partitioned batches
first.
