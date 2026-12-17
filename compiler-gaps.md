# Stag compiler gaps found while writing Incr

These are the gaps I hit against stag `main` (046786da), with their status on branch `fix/incr-prereqs`. Each has a minimal
reproducer: one project with a `stag-project` file and a library `g`, built
with `stag-build build`.

## A. A `yield_from` in argument position makes the frame uncopyable

**Fixed** on stag `fix/incr-prereqs`.

```ocaml
let child = fun (_ : unit) =>
  yield 1;
  2

let body = fun (_ : unit) =>
  Int.add 1000 (yield_from child ())

let fork (_ : unit) =
  let mut a = body in
  let _ = resume (&a) () in
  copy a
```

The build fails with: `No implicit Copy for ... in what the frame holds (1):
closures and code values have automatic Free but not automatic Copy`.

The frame seems to keep the partial application `Int.add 1000` live across
the yield. Binding the yield's result first works:
`let x = yield_from child () in Int.add 1000 x`.

That form is the one Incr's docs and tests use. It's still a trap for users,
because a node body written in the natural way silently loses checkpointing.
Partial applications of known functions (and of toplevels) could be
represented by their arguments, which would make them copyable.

## B. A sealing interface drops `Copy` from every coroutine frame it exports

**Fixed** on stag `fix/incr-prereqs`.

```ocaml
(* lib2/r.stag, library lib2 *)
let read (x : int) = fun (_ : unit) =>
  yield 0;
  x
(* lib2/r.stagi: the inferred interface, as [%%generated] writes it *)
val read : int -> (unit =[int]=> int)[_]

(* g/a.stag, library g (libraries lib2) *)
let body = fun (_ : unit) =>
  let x = yield_from (Lib2.R.read 1) () in
  x
let fork (_ : unit) =
  let mut a = body in
  let _ = resume (&a) () in
  copy a
```

The build fails with: `No implicit Copy ...: the coroutine's frame is sealed
by a signature, which does not say what it holds`.

Incr's `read`, `read_local` and `read_result` return coroutines that node
bodies `yield_from`. So any `.stagi` for `incr.stag`, even the
`[%%generated]` inferred one, makes every user body non-checkpointable.
`incr.stag` therefore has no interface for now; the internal modules
(`handle`, `scheduler`, `runners`, `recompute_heap`) do have one.

A fix needs a way to say in a signature that a frame is copyable (or free),
e.g. `(a =[y]=> r)[_ : Copy]`, or exporting an abstract frame type together
with its `Copy` instance. The inferred interface should then carry it.

## C. `Return v -> absurd v` on a `never`-returning generic frame is "unused", but removing it is "non-exhaustive"

**Fixed** on stag `fix/incr-prereqs`.

```ocaml
let f {F : Free with type t = (unit =[int]=> never)['k]} (p : ptr[F.t] @ local) : int =
  match resume p () with
  | Yield y -> y
  | Return v -> absurd v
```

This gives `Warning: This case is unused [unused-arm]`. Without the arm,
the build fails with `This match is not exhaustive: it does not cover
Return _`. The two checks disagree on whether `step[_, never]` has a
`Return` case, and the code can't silence both. (`sink/runners.stag`'s
stream runner hits this, so the build always prints that warning.)

## D. `yield_from` of a hand-written `Coroutine` instance makes the frame uncopyable

**Fixed** on stag `fix/incr-prereqs`.

```ocaml
type once = { started : bool }
implicit module Once_copy : Copy with type t = once = struct
  type t = once
  let free (_ : t @ local) = ()
  let copy (x : t) = x
end
implicit module Once : Coroutine with type t = once with type arg = unit
    with type yield = int with type ret = string = struct
  type t = once  type arg = unit  type yield = int  type ret = string
  let resume (c : ptr[t] @ local) (_ : unit) : step[int, string] =
    match c.*.started with
    | false -> c.*.started <- true; Yield 1
    | true -> Return "done"
end
let body = fun (_ : unit) =>
  let s = yield_from { started = false } () in
  s
let fork (_ : unit) =
  let mut a = body in
  let _ = resume (&a) () in
  copy a
```

The build fails with: `closures and code values have automatic Free but not
automatic Copy`, even though the child `once` has a `Copy`.

The parent frame should hold just the child (`once`), with the instance
resolved statically. Because of this, Incr's `read` can't be a cheap
hand-written state machine; it's a coroutine literal instead (see
DESIGN.md).

## E. Crash: Copy of a frame capturing `array[T]`, where T's `Copy` comes from a sealed file

**Partly fixed** on stag `fix/incr-prereqs` (e5d4b6e7): sink's `handle.stagi` is restored and the whole suite passes on both backends, but the minimal reproducer below (`/tmp/gapE`) still crashes with the same error.

```
(* h/handle.stag *)
type t['a] = {cell : ptr['a]}
implicit module Copy ['a] : Copy with type t = t['a] = struct
  type nonrec t = t['a]
  let free (_ : t @ local) = ()
  let copy (x : t) = x
end
(* h/handle.stagi *)
type t['a] = {cell : ptr['a]}
implicit module Copy ['a] : Copy with type t = t['a]
(* h/h.stag *)
type t['a] = Handle.t['a]
let read (n : t['a]) = fun (_ : unit) => yield 0; n.cell.*
let node {C : Copy with type t = (unit =[int]=> 'a)['k]} (body : C.t) : C.t = C.copy body
(* g/a.stag, library g depends on h *)
let make (inputs : array[H.H.t[int]]) =
  H.H.node (fun (_ : unit) =>
    let loop (i : int) (acc : int) =
      match Int.lt i (Array.length inputs) with
      | false -> acc
      | true ->
        let x = yield_from (H.H.read inputs.[i]) () in
        loop (Int.add i 1) (Int.add acc x)
    in
    loop 0 0)
```

The compiler crashes with `Uncaught exception: ("Program_env.toplevel: not
found" (name H.Handle.Copy.free))`. It doesn't always happen in sink: it
depends on what other test files force. Until this is fixed, sink has **no
`handle.stagi`** (a temporary workaround). Restore the interface (`type
t['a]`, `implicit module Copy`, and the functions incr.stag uses) once this
is fixed.

## F. Compiled code segfaults when freeing snapshots of a frame holding `[_ : Copy]`-sealed child frames

**Fixed** on stag `fix/incr-prereqs` (46367923): the reproducer and
sink's whole suite pass with `-compiled`. It crashed only with
`-compiled`; the interpreter passed, and so did the compiled code if
`h/h.stagi` was removed.

```
(* h/h.stag *)
type t['a] = {cell : ptr['a]}
implicit module T_copy ['a] : Copy with type t = t['a] = struct
  type nonrec t = t['a]
  let free (_ : t @ local) = ()
  let copy (x : t) = x
end
let make (x : 'a) : t['a] = {cell = Ptr.make x}
let read (n : t['a]) = fun (_ : unit) =>
  yield 0;
  n.cell.*
(* h/h.stagi *)
type t['a]
implicit module T_copy ['a] : Copy with type t = t['a]
val make : 'a -> t['a]
val read : t['a] -> (unit =[int]=> 'a)[_ : Copy]
(* g/a.stag (library g depends on h) *)
module type R = sig
  type k : unsized
  val mut co : k
  val restart : ptr[k] @ local -> unit
  val step : ptr[k] @ local -> option[int]
  val snapshot : ptr[k] @ local -> unit
end

let pack {C : Copy with type t = (unit =[int]=> int)['k]} (body : C.t) : (module R) =
  (module struct
    type k = C.t
    let mut co = C.copy body
    let snaps : array[box[C.t]] = [||]
    let restart (p : ptr[C.t] @ local) =
      let loop _ =
        match Array.pop snaps with
        | Some s -> C.free s.*; loop ()
        | None -> ()
      in
      loop ();
      C.free p.*;
      p.* <- C.copy body
    let step (p : ptr[C.t] @ local) =
      match resume p () with
      | Yield _ -> None
      | Return r -> Some r
    let snapshot (p : ptr[C.t] @ local) = Array.push snaps (Box.make (C.copy p.*))
  end : R)

let%expect_test "package, snapshots, restart" =
  let inputs = Array.init 3 (fun (i : int) -> H.H.make (Int.add i 1)) in
  let r = pack (fun (_ : unit) =>
    let loop (i : int) (acc : int) =
      match Int.lt i (Array.length inputs) with
      | false -> acc
      | true ->
        let x = yield_from (H.H.read inputs.[i]) () in
        loop (Int.add i 1) (Int.add (Int.mul acc 10) x)
    in
    loop 0 0) in
  let module R = (val r : R) in
  let run _ =
    let loop _ =
      match R.step (&R.co) with
      | None -> R.snapshot (&R.co); loop ()
      | Some v -> v
    in
    print_int (loop ())
  in
  run ();
  R.restart (&R.co);
  run ();
  [%expect {| 123123 |}]
```

`stag-build test -compiled` fails with: `Crashed: killed by sigsegv`. The
snapshots alone are fine. The crash is in `restart`, which `C.free`s the
boxed snapshots (each suspended inside the sealed `read` child) and then the
finished frame.

Because of this, sink's `incr.stagi` makes every compiled test that restores
or drops checkpoints crash. This is the only thing blocking the interface.

## G. A sealed abstract type in an implicit argument's `with type` constraint is seen through at instantiation

**Open** on stag `fix/incr-prereqs` (e5d4b6e7). It blocks the generative
`Make ()` brand: every Incr function taking a frame needs
`{C : Copy with type t = (unit =[req]=> 'a)['k]}` with `req` abstract
(branded), whether sealed by a `.stagi` or by a functor's result signature.

```
(* p/eng.stag *)
module Req = struct
  type t = Need of int
end

type req = Req.t

let run {C : Copy with type t = (unit =[req]=> 'a)['k]} (c : C.t) : 'a =
  let co = Ptr.make (C.copy c) in
  let loop _ =
    match resume co () with
    | Yield _ -> loop ()
    | Return v -> v
  in
  loop ()

(* p/eng.stagi *)
type req
val run : {C : Copy with type t = (unit =[req]=> 'a)['k]} -> C.t -> 'a

(* t/t.stag *)
let%expect_test "sealed" =
  print_int (P.Eng.run (fun (_ : unit) => 3));
  [%expect {| 3 |}]
```

```
File "t/t.stag", line 2, characters 13-22:
Error: This expression has type P.Eng.req but an expression was expected of type P.Eng.Req.t
```

Through a functor (`module Make (X : sig end) : S = struct type req = Req.t
let run {C : ...[req]...} c = drive {C} c end`, applied as
`Make (struct end)`), the error is inside the body at `drive {C}`:
`This expression has type P.Brand.Req.t but an expression was expected of
type P.Brand.Make(T.A#1).req`. A plain (non-implicit) frame argument
`(unit =[req]=> int) -> int` works in both cases.

## H. The prelude's `Eq.equal` and `Ord.compare` take writable arguments

**Open** (stdlib). `Eq.equal : t @ local -> t @ local -> bool` (and
`Ord.compare`) don't promise not to mutate their arguments, so a function
typed `'a @ local read_only -> 'a @ local read_only -> bool` can't call
them:

```
let equal {E : Eq} : 'a @ local read_only -> ... = fun a b -> E.equal a b
Error: This is read_only, ... but must be at most writable, because it is
annotated local (at <prelude>:37:18-23)
```

Incr's cutoffs (`Cutoff.t`, compared old and new values) should be
`read_only`, but `Cutoff.equal {E : Eq}` builds one from `Eq`, so they stay
`@ local` until `Eq`/`Ord` take `@ local read_only` arguments (which every
equality and comparison can).

## I. Freeing a frame that ran to its end leaks its captured values

**Fixed** at 1b41ba32 (a frame holds its captures until freed, also after
it returned or raised; returning a capture itself aliases it: return a
copy). Was open on both backends at e5d4b6e7: `free` of a fresh, copied
or suspended frame calls the captured values' `Copy.free`, but once the
frame has returned neither the return nor a later `free` does, so each
copy of a frame that is run to its end leaks what it captured:

```stag
(* Tracked counts its copies and frees. *)
let go {C : Copy with type t = (unit =[int]=> int)['k]} (c : C.t) (t : Tracked.t) =
  let r = Ptr.make (C.copy c) in         (* copies=1 *)
  let loop _ = match resume r () with Yield _ -> loop () | Return _ -> () in
  loop ();
  C.free r.*                             (* frees stays 0 *)

let () =
  let t = ... in
  go (fun (_ : unit) => yield 1; Int.add t.id 1) t
```

(Full repro: a frame freed while suspended gives copies=3 frees=3; the same
run to its end gives copies=4 frees=3.) Incr's value runners copy the body
for each run and free the previous run's (returned) frame, so every
recompute of a node whose body captures a value with a non-trivial
`Copy.free` leaks one copy of it (test/review3_abort.stag shows the live
count growing). Nothing in the library can free the captures itself.

## J. A library's `.stagi` and module type paths can't see later units

**Fixed** at 1b41ba32 (units are ordered by their path references). Was open at 2c755cc5: Within one library, a `.stagi` (any
reference: `type bar = Sigs.foo`, `include Sigs.Brand`, `module A = Sigs`)
and a module type path in a `.stag` (`module type S = Sigs.S`) give
`Unbound module Sigs` when `sigs.stag` sorts after the referring unit
(`brand.stag`), although value references (`Sigs.version`) in the `.stag`
resolve. Renaming the unit so that it sorts first (`asigs.stag`) makes
them work, so it looks like those references aren't dependencies and units
are checked in name order. Repro: `/tmp/gapM` (library `p` with `brand.stag`,
`brand.stagi` = `include Sigs.Brand`, `sigs.stag` declaring the module types).
This rules out the `incr_intf.stag` naming of AGENTS.md for `incr`
(`incr` < `incr_intf`).

## K. Functors applied in a function are not generative

Not a bug, but it shapes the brand: functor applications are expanded at
compile time, an argument written `struct end` makes a fresh instance only
syntactically, applications to the same path share one instance and its
state, and there are no generative functors (`module Make () : S` is a parse
error: "Expected a functor parameter's name, found `)`"). Inside a function,
`let module B = Make (struct end) in` is rejected ("Functor application
with a non-path module expression is not supported inside a local
module"), and `let module U = struct end in let module B = Make (U) in`
fails with `Unbound module U`. So `Make (struct end)` can brand a graph per
written application, but can't make a graph per run-time call (e.g. one
per seed of a randomised test).

## G2. Sealed type in an implicit's constraint, passed on to a function with an interface

**Open** (compiler, at 2c755cc5; a remaining case of G). G's repro works,
but when the function taking `{C : Copy with type t = (unit =[req]=> 'a)['k]}`
(with `type req` abstract in its `.stagi`, `= Req.t` in the `.stag`) passes
`{C}` on to a function of another unit that has a `.stagi` and expects
`(unit =[Req.t]=> 'a)['k]`, the caller's instance is seen with the sealed
type: `Error: This expression has type P.Eng.req but an expression was
expected of type P.Areq.Req.t` (at the `Bdrv.run {C} c` call in `eng.stag`).
Without `bdrv.stagi` it compiles. Repro: `/tmp/gapG2` (`areq.stag` defines
`Req`; `bdrv.stag(i)` resumes the frame; `eng.stag(i)` seals `req` and
calls `Bdrv.run`). This is what keeps `Incr.req` from being abstract
(`Incr.node` passes its body to `Runners.value_runner`).

## G3. Sealed type in an implicit's constraint, passed on again inside the callee's unit

**Fixed at 10009d1b**: `Incr.req` and `Incr.Reader.t` are abstract.
(Was open at 3baf4fc4; a remaining case of G2.) G2's repro now
works, but if the function receiving the instance (here `Bdrv.run`, whose
`.stagi` expects `(unit =[Areq.Req.t]=> 'a)['k]`) passes `{C}` on once
more, to another function of its own unit (`make {C} c`, which builds a
first-class module resuming the frame), the instance is still seen with
the caller's sealed type: `Error: This expression has type P.Areq.Req.t
but an expression was expected of type P.Eng.req` (`bdrv.stag` line 15).
In sink the same shape gives `No implicit Coroutine for t = (unit
=[Sink.Incr.req]=> int)[...], yield = Sink.Graph.Req.t` in
`Runners.value_runner`'s `resume`. Repro: `/tmp/gapG3` (`stag-build
test`). This is what still keeps `Incr.req` from being abstract.

## N. No GC statistics in the stdlib

**Open.** The runtime is garbage collected and counts its live words, but
no stdlib function collects or reports them (in the compiled runtime
`stag_gc_fill_stats` isn't linked, and `stag_gc_stats` returns a struct,
which `external` can't bind portably). So a test can't measure what a
state retains directly: `Incr.Debug.retained_nodes`
(`test/lifetime.stag`) counts the nodes the oracle reaches from the
state's roots, a list kept by hand beside `State_data` (a gap to redesign:
a `Gc.live_words`/`Gc.collect` in the stdlib, on both backends, would let
retention tests measure the heap instead).

## L. No array capacity (fixed at 26c9ffbc)

`Array` exposes `length` but not capacity, so `Incr.Debug.words`
(`test/footprint.stag`) counts arrays by length: a lower bound for arrays
that grew and then shrank (read logs, parents). An `Array.capacity` would
make the measurement exact.

## M. `read_only` is only deep (resolved in the library)

There is no shallow read-only mode for an array of pointers. sink no
longer needs one: `Graph.deps`/`reads`/`new_reads`/`observer_entries`
return a `View.t` (`sink/view.stagi`), an abstract read-only view whose
elements stay writable, so the arrays are written only through the records
holding them, by type rather than by convention.
