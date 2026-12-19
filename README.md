# sink

A Stag project. Its library `sink` provides `Sink.Incr`, a self-adjusting
computation library whose node bodies are resumable coroutines. It is
specified in `stag/docs/incr.md`. `DESIGN.md` gives the architecture and
every deviation from incr.md. `compiler-gaps.md` lists the compiler gaps
found along the way.

```ocaml
module I = Sink.Incr

let st = I.State.create ()
let a = I.Var.create st 1
let b = I.Var.create st 2
let wa = I.Var.watch a
let wb = I.Var.watch b
let sum = I.node st (fun (r : I.Reader.t) =>
  let x = yield_from (I.read wa) r in
  let y = yield_from (I.read wb) r in
  Int.add x y)
let o = I.Observer.create sum
(* I.State.stabilize st; I.Observer.value_exn o = 3 *)
```

## Building and testing

The commands use the `stag-build` binary from a stag checkout:

```sh
stag-build test incr_test                           # interpreter
nix develop ~/dev/stag -c stag-build test -compiled  # LLVM, including sweeps
nix develop ~/dev/stag -c stag-build test -js        # JavaScript, including sweeps
```

`test/` (`incr_test`) holds the unit, regression and scaling tests, with
the randomised differential tests at a few seeds each, so that it runs
interpreted in under half an hour. `sweeps/` (`incr_sweeps`) runs
the same differential tests over all their seeds and sizes. Run the sweeps
on LLVM and JavaScript. Interpreting them takes hours. Their generators,
reference evaluators and oracles are in the library `harness/`
(`incr_harness`), with the tests' printing helpers (`Util`).

## Not yet done

- `Incr_map` (diff-based maps) and the SQL layer from incr.md.
- Fused code generation of static subgraphs.
