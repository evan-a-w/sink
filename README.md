# Sink

Sink is a Stag library for incremental computation. Describe a result once,
observe it, then change the inputs. Each call to `State.stabilize` brings
observed results up to date, reusing cached work wherever it can.

## Try it

From the Sink checkout, create `example/stag` with this build rule.

```lisp
(executable (name example) (libraries sink))
```

Put the following in `example/example.stag`. A basket uses the sale price
only while a promotion is active.

```ocaml
module I = Sink.Incr

let main =
  let st = I.State.create () in
  let quantity = I.Var.create st 2 in
  let promotion = I.Var.create st false in
  let regular = I.Var.create st 10 in
  let sale = I.Var.create st 8 in
  let price =
    I.bind (I.Var.watch promotion) (fun active ->
      match active with
      | true -> I.Var.watch sale
      | false -> I.Var.watch regular)
  in
  let total = I.map2 (I.Var.watch quantity) price Int.mul in
  let basket = I.Observer.create total in
  let show (_ : unit) =
    I.State.stabilize st;
    print_endline (Int.to_string (I.Observer.value_exn basket))
  in
  show ();
  I.Var.set sale 7;
  show ();
  I.Var.set promotion true;
  show ();
  I.Observer.disallow_future_use basket
```

Run `stag-build compile example -o example.exe && ./example.exe` with
Stag and its native toolchain on your path. The output is `20`, `20`, then
`14`. Changing the sale price leaves the total alone while the promotion
is off. When it starts, `bind` switches dependencies and picks up the latest
sale price.

## Local bindings

For longer callbacks, add `module Let = Sink.Let_syntax` next to the alias
for `Sink.Incr`. The example above can then define `price` and `total` as
follows.

```ocaml
  let price =
    let%apply.Let.bind active = I.Var.watch promotion in
    match active with
    | true -> I.Var.watch sale
    | false -> I.Var.watch regular
  in
  let total =
    let%apply.Let.map2 count cost = (I.Var.watch quantity, price) in
    Int.mul count cost
  in
```

Use `let%apply.Let.map x = node in body` for one fixed input.
Both `map` and `map2` expect the body to produce a value. The body of
`bind` returns a node. Each macro expands to the corresponding `Incr`
call. The pair in `map2` supplies two separate arguments, so no extra
node is created to combine them.

## How updates work

- **Inputs.** A state owns a graph. Keep all nodes in a computation in the
  same state. `Var.watch` turns an input into a node. Batch writes before
  stabilising. Only the latest write to each variable takes effect.
- **Demand.** Observers keep their results and the dependencies needed to
  compute them active. Release observers with `disallow_future_use`.
  Use `Observer.value` to handle `Value`, `Error` and `Cycle` explicitly.
- **Dependencies.** Use `map` or `map2` for fixed inputs and `bind` to
  select a node. For more complex control flow, write a coroutine with
  `I.node`. Sink records the reads it actually makes. For example, this
  can replace the definition of `price` above.

```ocaml
  let price =
    I.node st (fun (r : I.Reader.t) =>
      let active = yield_from (I.read (I.Var.watch promotion)) r in
      match active with
      | true -> yield_from (I.read (I.Var.watch sale)) r
      | false -> yield_from (I.read (I.Var.watch regular)) r)
  in
```

Sink caches each result and the sequence of reads that produced it. When
an input changes, the scheduler checks affected nodes in dependency order.
If all their reads are unchanged, it reuses the cached results. A new read
of a stale node suspends the reader until that dependency is up to date.

Sink can replay a body from the start or a saved checkpoint. Compute
from stable captures and tracked reads. Put effects
such as logging in `Observer.on_update_exn`, which runs after stabilisation
when the observed result changes.

For responsive applications, `State.stabilize_with_fuel` limits scheduler
steps. Call it again on `Incomplete`. A long body can yield control with
`yield_from (I.poll ()) r`. After a pause or cancellation, finish a
stabilisation before reading observers.

## What costs time and space?

A change can affect every observed result. Sharing intermediate nodes
reduces duplicate work. In [the fan benchmark](bench/fan/fan.stag), changing
one of 512 inputs after initial stabilisation recomputes just the nine
`map2` nodes on its path to the root. Checking dependencies also costs time.

- **Stop propagation.** By default, `Var.create`, `map`, `map2` and `bind`
  use `Cutoff.never`. Their `_with_cutoff` variants can keep the previous
  value when the new one is equivalent. This saves downstream work. The
  producer still computes the candidate value and pays for the comparison.
- **Reuse work.** Checkpoints copy and retain coroutine frames so a changed
  read can skip an expensive prefix. [Sink.Memo](sink/memo.stagi) shares
  nodes by key and lets you bound the idle entries kept warm.
- **Measure.** Inspect `I.State.stats st` with `I.State.Stats.recomputes`,
  `verifications`, `snapshots` and `restores`. To measure instructions,
  run `stag-build compile fan -o fan.exe` then
  `valgrind --tool=callgrind ./fan.exe`. Try `chain` and `bind` for linear
  propagation and switching dependencies.

See the [public API](sink/incr.stagi) for node options, signals and scans.
Run `stag-build test incr_test` for the interpreter suite. Run
`stag-build test -compiled` or `stag-build test -js` to include the full
randomised sweeps.
