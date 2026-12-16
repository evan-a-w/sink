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
let sum = I.node st (fun (_ : unit) =>
  let x = yield_from (I.read wa) () in
  let y = yield_from (I.read wb) () in
  Int.add x y)
let o = I.Observer.create sum
(* I.State.stabilize st; I.Observer.value_exn o = 3 *)
```

## Building and testing

The commands use the `stag-build` binary from a stag checkout:

```sh
stag-build test                                  # interpreter (needs stag fix/incr-prereqs)
nix develop ~/dev/stag -c stag-build test -compiled   # LLVM backend
```

## Not yet done

- `Incr_map` (diff-based maps) and the SQL layer from incr.md.
- Fused code generation of static subgraphs.
