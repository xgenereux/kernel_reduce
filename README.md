# kernel_reduce

A Lean 4 attribute that generates the *kernel-friendly twin* of a definition or of a theorem
statement written in ordinary notation.

Let `c` be an arbitrary computation over `Nat` values which returns a `Bool`.
A goal `c = true` can be proved by `Eq.refl true`, and Lean's kernel evaluates closed `Nat`
arithmetic with GMP, so this is fast. However, the type classes behind Lean's ordinary notation can
cause unnecessary slowdowns. Indeed, `2` elaborates to `OfNat.ofNat Nat 2 (instOfNatNat 2)` and
`a + b` to `HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) a b`, which the kernel must unfold to
reveal the underlying literal `2` and `Nat.add`. In projects that certify large computations, this
overhead becomes significant. One solution is to simply use the raw notation directly and
completely avoid notation that relies on type class inference, at the cost of readability.

On the tolerance check below, the raw form is about 1.6 times faster in the kernel. On loops the
gap is much larger: 3.6 times for a fold over a list of 2000 numbers, 70 times for a bounded
quantifier over 1000 values.

This project introduces the attribute `@[kernel_reduce]`. Tagging a definition or theorem in
ordinary notation with `@[kernel_reduce]` generates its *kernel-friendly twin*, in raw notation,
with the proof that the two agree. This keeps the code readable. In practice it is also slightly
faster than raw code written by hand, because the automated pass is more thorough.

```lean
import KernelReduce

@[kernel_reduce] def withinTol (x y d : Nat) : Bool :=
  x ≤ y + d && y ≤ x + d

#print withinTol.raw
/-
def withinTol.raw : Nat → Nat → Nat → Bool :=
  fun x y d => Bool.rec false (y.ble (x.add d)) (x.ble (y.add d))
-/

#check @withinTol.raw_eq   -- ∀ (x y d : Nat), withinTol.raw x y d = withinTol x y d

example : withinTol.raw 1000003 1000000 5 = true := Eq.refl true
```

The kernel checks the last line in about 18 µs; the same statement about `withinTol` takes about
30 µs.

## Installation

In `lakefile.toml`:

```toml
[[require]]
name = "kernel_reduce"
git = "https://github.com/xgenereux/kernel_reduce"
rev = "main"
```

then `lake update kernel_reduce` and `import KernelReduce`. The toolchain is pinned in
`lean-toolchain` (Lean 4.35.0); the library and its tests also pass on 4.36.0 and 4.37.0-rc1.

## On a definition

`@[kernel_reduce] def f (xs) := body` generates `f.raw` (`f` in kernel spelling),
`f.raw_eq : ∀ xs, f.raw xs = f xs` and `f.raw_def : f.raw = f`. In `f.raw`:

* `Nat` and `Bool` notation is unfolded: `a + b` is `Nat.add a b`, a numeral is a raw literal;
* `decide`, `if`, `&&`, `||`, `!`, `==`, `min`, `max`, `∣` become `Nat.ble`, `Nat.beq` and
  `Bool.rec`;
* a bounded quantifier (`∀ i < n`, `∃ i ≤ n`, `∀ x ∈ l`, …) becomes a loop;
* structural recursion over `Nat`, lists, trees and similar types becomes a direct recursor,
  well-founded recursion over a `Nat` measure becomes recursion on fuel, and a `match` becomes a
  recursor;
* a call to another tagged function, or to a listed library function, is a call to its twin.

Anything over another type (`Int`, a field, …) is left as written, so mixed definitions are safe
to tag.

```lean
@[kernel_reduce] def allSmall (n : Nat) (f : Nat → Nat) : Bool := decide (∀ i < n, f i ≤ 10)

#print allSmall.raw
/-
def allSmall.raw : Nat → (Nat → Nat) → Bool :=
  fun n f => Nat.rec true (fun i ih => KernelReduce.allStep ((f i).ble 10) ih) n
-/

example : allSmall.raw 6 (fun i => 2 * i) = true := Eq.refl true

-- a long check: leave it to the kernel
theorem big : allSmall.raw 100000 (fun i => i % 7) = true := by kernel_decide
```

`Eq.refl true` is checked by the elaborator first, which gives up after about 300 steps of a
loop; `by kernel_decide` (below) sends the check to the kernel alone.

## On a theorem

`@[kernel_reduce] theorem T …` generates `T.raw`, proved by `T`. Each decidable hypothesis in the
kernel fragment becomes a Boolean check `… = true`, which the caller proves by `Eq.refl true`;
the conclusion and the other hypotheses get the raw spelling.

```lean
@[kernel_reduce] theorem half_le (a b : Nat) (z : Int) (h : 2 * a ≤ b) (hz : z = a) :
    2 * z ≤ (b : Int) := by
  subst hz; exact_mod_cast h

#check @half_le.raw
-- ∀ (a b : Nat) (z : Int), (Nat.mul 2 a).ble b = true → z = ↑a → 2 * z ≤ ↑b

example : 2 * (21 : Int) ≤ (50 : Nat) := half_le.raw 21 50 21 (Eq.refl true) rfl
```

* `@[kernel_reduce pack]` merges the Boolean checks into one, `T.ok … = true`, so that one
  evaluation replaces several.
* `@[kernel_reduce keep h₁ h₂ …]` leaves the named hypotheses as propositions, for a caller that
  proves them by a lemma.

## Library functions

`import KernelReduce` brings twins of about sixty core functions, so a tagged definition that
calls them calls their twins:

```lean
@[kernel_reduce] def spread (l : List Nat) (k : Nat) : Bool :=
  l.all (· ≤ k) && l.foldl (· + ·) 0 ≤ 10 * l.length

#print spread.raw
/-
def spread.raw : List Nat → Nat → Bool :=
  fun l k =>
    Bool.rec false ((List.foldl.raw (fun x1 x2 => x1.add x2) 0 l).ble (Nat.mul 10 (List.length.raw l)))
      (List.all.raw l fun x => x.ble k)
-/
```

* `List`: `length`, `foldl`, `foldr`, `all`, `any`, `map`, `filter`, `append`, `reverse`,
  `zipWith`, `zip`, `range`, `replicate`, `take`, `drop`, `headD`, `head?`, `isEmpty`, `getLast`,
  `getLast?`, `getLastD`, `flatten`, `flatMap`, `and`, `or`, `find?`, `countP`, `takeWhile`,
  `dropWhile`, `unzip`, `zipIdx`, `filterMap`, `partition`, `span`, `intersperse`, `splitAt`,
  `dropLast`, `sum`, `elem`, `contains`, `count`, `max?`, `min?`;
* `Nat`: `pred`, `repeat`, `sqrt`, `testBit`, `lcm`;
* `Option`: `map`, `bind`, `elim`, `getD`, `isSome`, `isNone`, `any`;
* `Bool.toNat`, `Prod.map`.

Each was admitted on a kernel timing, at least 1.2 times faster than the core function: the
recursive `List` functions are 2 to 4 times faster (`List.length` on 2000 elements: 28.3 ms
against 7.4 ms), `List.max?` on `Nat` 52 times. `lake env lean bench/CoreTwins.lean` prints the
tables.

When a twin calls a recursive function that has no twin, the attribute warns and names it.
`@[kernel_reduce!]` on the definition generates those twins too, callees first; a library should
prefer it to `attribute [kernel_reduce] g` on an imported `g`, which declares the global name
`g.raw`.

## The tactic `kernel_decide`

`kernel_decide` proves a decidable proposition by evaluating its kernel spelling in the kernel.

* On a check of `T.raw` it is `Eq.refl true` without the elaborator, so it has no limit on the
  length of the check: `half_le.raw 21 50 21 (by kernel_decide) rfl`.
* On an ordinary goal it converts first, so `T` itself can be cited, tagged or not:
  `half_le 21 50 21 (by kernel_decide) rfl`.

Build time per citation (CPU, in a file of 200 citations):

| hypotheses of `T` | `T.raw … (Eq.refl true)` | `T.raw … (by kernel_decide)` | `T … (by kernel_decide)` | `T … (by decide +kernel)` |
|---|---|---|---|---|
| `2 * a ≤ b` | 0.6 ms | 0.8 ms | 2.4 ms | 0.9 ms |
| three, one of them `∀ i < 40, …` | 1.4 ms | 1.2 ms | 7.8 ms | 3.5 ms |
| `∀ i < 400, i * a ≤ b * b` | fails | 2.0 ms | 5.4 ms | 55.7 ms |

So cite `T.raw` when speed matters, with `by kernel_decide` by hand or `Eq.refl true` built by a
metaprogram. Citing `T` with `by kernel_decide` is the convenient form: it re-converts the goal at
each use, which costs more than it saves on small checks and pays off on heavy ones.

## Good to know

* **Look at the result.** `#print f.raw` shows what the kernel will evaluate. The attribute warns
  when a twin keeps a `decide`, `if` or `match` it could not convert (a comparison of `Int`s,
  say), and when a recursive definition could not be given a direct recursion.
* **`module` files.** A public definition must have its body exposed (`@[expose]`) to be tagged.
* **Axioms.** The generated proofs add `propext` and `Quot.sound` at most to the axioms of the
  declaration they are generated from; evaluating a twin adds none.
* **Scope.** Only `Nat` and `Bool` are converted. `Int`, `Fin`, `UInt64`, `BitVec` and `Rat`
  could be built on the same lines and are not yet.
* **The twins are for the kernel.** They are not compiled: compiled code that mentions `f.raw`
  runs `f`.

## More

[`docs/Reference.md`](docs/Reference.md) has the details: the full list of what is converted,
recursion and how to write a loop the kernel evaluates fast, how the library functions are chosen,
`kernel_reduce!`, `pack` and `keep` with examples, how `kernel_decide` works, the warnings, the
limits, and future work.

## Development

    lake build                            # the library
    lake test                             # the tests; a failing `#guard_msgs` is an error
    lake env lean bench/CoreTwins.lean    # kernel timings of the library twins (about a minute)
    lake env lean bench/Examples.lean     # kernel timings of the examples above

The tests pin the printed twins with `#guard_msgs`. After a deliberate change of shape, replace
the docstrings by what the build prints.
