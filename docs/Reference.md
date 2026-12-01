# kernel_reduce: reference

What the [README](../README.md) leaves out. The implementation is described in the module
documentation of `KernelReduce.lean` and of the files under `KernelReduce/`.

Only core Lean is imported, so the library can sit below Mathlib or be used without it. Its files
are `module`s; both `module` files and plain files can import it.

## What a twin contains

In `f.raw`:

* `Nat` and `Bool` instance projections are unfolded: `a + b` is `Nat.add a b`, a numeral is a raw
  literal, and so on;
* `decide` and `if` on `Nat` comparisons are `Nat.ble`, `Nat.beq` and `Bool.rec`; `&&`, `||` and
  `!` are `Bool.rec`, and so are `==`, `!=`, `^^` and `=` between two `Bool`s; `min a b` is
  `Bool.rec b a (a.ble b)`;
* `a ∣ b` is `(b.mod a).beq 0`;
* a bounded quantifier, `∀ i < n`, `∃ i < n`, `∀ i ≤ n`, `∃ i ≤ n` over `Nat` or `∀ x ∈ l`,
  `∃ x ∈ l` over a list, is a recursor: `∀ i < n, p i` is
  `Nat.rec true (fun i ih => KernelReduce.allStep c ih) n`, with `c` the test of `p i`. It stops
  at the first `i` that fails. The step is a definition (`allStep c ih` is `Bool.rec false ih c`)
  because that keeps the kernel's stack flat;
* a `match` that takes a structure apart is projections;
* a call to a function that has a twin is a call to the twin.

Instances over any other type (`Int`, a field, …) are left alone.

### Recursion and matches

* **Structural recursion** over `Nat`, `List α`, a tree, or an inductive type declared for the
  purpose becomes a direct `T.rec`, when each case uses only the results for the recursive fields
  of its constructor. The type may have parameters. It may not be mutual, nested, reflexive (a
  field `Nat → T`) or an indexed family.
* **Well-founded recursion** over a `Nat` measure becomes recursion on fuel whose base case is `f`
  itself, so no bound on the fuel has to be proved.
* **Any other recursive definition** gets the twin of the term Lean compiled it to (`brecOn`,
  `WellFounded.fix`), and a warning that says why. That twin is correct, but slow in the kernel
  or not evaluable by it.
* **A `match`** on a term of such a type becomes `T.rec` applied to it, with the alternatives as
  minor premises. Several discriminants and nested patterns give nested recursors.

### Writing a loop the kernel evaluates fast

The kernel re-instantiates what is under a recursor's binders each time it takes that case. A
loop is fastest when each case is a single application of a definition to variables. Write the
step as a function of its own, tagged too, and pass it the recursive call as a continuation, with
the loop's remaining arguments last and in the loop's order:

```lean
/-- one step: check a term, then run the rest of the loop on the new total -/
@[kernel_reduce] def sumStep (x : Nat) (rest : Nat → Bool) (acc : Nat) : Bool :=
  x ≤ 100 && rest (acc + x)

@[kernel_reduce] def sumIs (n : Nat) : List Nat → Nat → Bool
  | [], acc => acc == n
  | x :: xs, acc => sumStep x (sumIs n xs) acc

#print sumIs.raw
-- fun n x x_1 =>
--   List.rec (motive := fun x => Nat → Bool) (fun x => x.beq n)
--     (fun head tail tail_ih => sumStep.raw head tail_ih) x x_1
```

The tool does not rearrange a body: the twin has the shape of what was written.
`KernelReduceTest/Recursion.lean` has more shapes.

## Library functions

The README lists the core functions whose twins come with `import KernelReduce`
(`KernelReduce/Core.lean`). A function is in the list when its twin is generated without a
warning, cannot panic, and makes the kernel at least 1.2 times faster in each of three runs of
`bench/CoreTwins.lean`. That file's header and the docstring of `KernelReduce/Core.lean` say how
each kind of function is measured and which were measured and left out (`Nat.blt`, `Nat.fold`,
…). The functions the kernel evaluates by GMP (`Nat.add`, `Nat.gcd`, `Nat.pow`, …) never get a
twin: it would replace GMP by a loop.

`List.sum`, `elem`, `contains`, `count`, `max?` and `min?` are generic over a class (`[Add α]`,
`[BEq α]`, …), and so are their twins. Where a generic twin is called at `Nat` or `Bool` in a
definition body or a Boolean check, the call is unfolded in place and converted with the rest, so
`l.sum` on a `List Nat` adds with `Nat.add`. At other types, and in the conclusion of a theorem,
the generic twin is called.

When a twin calls a recursive function that has no twin, the attribute says so:

```lean
@[kernel_reduce] def erased (l : List Nat) : Nat := (l.erase 0).length + 1
-- warning: kernel_reduce: `erased.raw` calls functions that have no twin and that the kernel
-- evaluates by their compiled recursion, which is slow: `List.erase`. `@[kernel_reduce!]` on this
-- declaration generates their twins; so does `attribute [kernel_reduce] List.erase` before it.
```

### `kernel_reduce!`: twins for what a twin calls

`@[kernel_reduce!]` does what `@[kernel_reduce]` does, and first generates the twins of the
functions that warning would name, and of the functions those call, callees first. `pack` and
`keep` combine with it. In a module `Example`:

```lean
@[kernel_reduce!] def erased' (l : List Nat) : Nat := (l.erase 0).length + 1

#print erased'.raw
-- fun l =>
--   (List.length.raw
--         (List.rec (motive := fun x => Nat → List Nat) (fun x => [])
--           (fun head tail tail_ih x => Bool.rec (head :: tail_ih x) tail (head.beq x)) l 0)).add
--     1

@[kernel_reduce!] def erasedInt (l : List Int) : Nat := (l.erase 0).length + 1

#print erasedInt.raw
-- fun l => (List.length.raw (KernelReduce.Reach.Example.List.erase.raw l 0)).add 1
```

* **Names.** A function declared in the current module gets the names it would get if it were
  tagged (`g.raw`, …). An imported function gets them under
  `KernelReduce.Reach.<current module>`, so that two modules that both reach `List.erase` can be
  imported together. Inside a module a reached twin is generated once and used by every later
  declaration.
* **What is reached.** Exactly what the warning would name. On a theorem, only the Boolean checks
  reach. Never reached: the functions the kernel evaluates by GMP, definitions whose body the
  module does not see, `unsafe`, `opaque` and `partial` definitions.
* **When it fails.** A recursive function is given a twin only when its recursion becomes a
  direct recursor or fuel. Otherwise what was generated for it is discarded, the twin calls the
  function itself, and the attribute warns with the reason. On full success it is silent.
  `set_option trace.kernel_reduce.reach true` shows what is tried.

`attribute [kernel_reduce] g` on an imported function `g` declares the global name `g.raw`. Two
libraries that do it for the same `g` cannot be imported together (`environment already contains
'List.erase.raw'`). A library should use `!`; a final application can use either.

## Theorems

Besides what the README says: an equation between two `Bool`s is a Boolean check too
(`(h : p x = false)` becomes `Bool.rec true false (p x) = true`), and the conclusion of a theorem
is only unfolded, not rewritten (`min a b` there is `if a.le b then a else b`). The attribute
applies to any declaration whose type is a proposition; only the statement is used.

### `pack`: one check for several hypotheses

`@[kernel_reduce pack]` merges the Boolean checks into a single hypothesis `T.ok … = true`, placed
where the last of them was. `T.ok` is a sum of truncated differences compared with `0`: `a ≤ b`
contributes `a - b`, `a = b` contributes `a - b` and `b - a`, any other Boolean `c` contributes
`Bool.rec 1 0 c`. It is a definition, not written out in the statement, because the kernel
instantiates the statement of `T.raw` once per argument when it checks an application.

```lean
@[kernel_reduce pack] theorem between (a b c : Nat) (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ a + 10) :
    b - a ≤ 10 := by omega

#check @between.raw   -- ∀ (a b c : Nat), between.ok a b c = true → (b.sub a).le 10
#print between.ok
-- fun a b c => ((a.sub b).add ((b.sub c).add (c.sub (a.add 10)))).beq 0

example : 5 - 3 ≤ 10 := between.raw 3 5 9 (Eq.refl true)
```

### `keep`: hypotheses that stay propositions

`@[kernel_reduce keep h₁ h₂ …]`, also `@[kernel_reduce pack keep h₁ …]`, leaves the named
hypotheses as propositions, in raw spelling, for a caller that proves them by a lemma.

```lean
@[kernel_reduce keep hP] theorem one_le_of_pow (N m P : Nat) (hP : N ^ m = P) (hN : 1 ≤ N) :
    1 ≤ P := by
  subst hP; exact Nat.pow_pos hN

#check @one_le_of_pow.raw
-- ∀ (N m P : Nat), N.pow m = P → Nat.ble 1 N = true → Nat.le 1 P
```

Without `keep`, `hP` would be `Nat.beq (Nat.pow N m) P = true`.

## `kernel_decide`

On a goal `b = true` whose `b` is already in kernel spelling (a check of `T.raw`), the tactic
proves it by `Eq.refl true` in an auxiliary theorem that the kernel checks at once. The elaborator
never evaluates it, so the length of the check is not limited.

On any other decidable goal, such as `2 * 21 ≤ 50`, it first

1. abstracts the literals into variables (`x0 * x1 ≤ x2`; a list or tuple literal is one
   variable);
2. converts that proposition as the attribute would, into a lemma
   `∀ x0 x1 x2, (x0.mul x1).ble x2 = true → x0 * x1 ≤ x2`;
3. checks `Nat.ble (Nat.mul 2 21) 50 = true` in the kernel as above, and closes the goal with the
   lemma.

The lemma is shared by every declaration of the file that meets the same shape when the goal is
built from imported functions, and by the uses within one declaration when the goal mentions a
function of the current module. The conversion itself runs at each use, about 0.9 ms of
elaboration, which is why citing `T.raw` is faster than citing `T` (see the table in the README).

The tactic fails, without falling back to anything else, when the check is false, when it
mentions a local variable, or when the goal is outside the kernel fragment (a comparison of
`Int`s, say); the last error points to `decide +kernel`. It generates no twins, and warns like
the attribute when the check calls a recursive function without one.

## Things to know

* **`module` files.** A public definition must have its body exposed (`@[expose]`, or an
  `@[expose] public section`) to be tagged: the twin unfolds the body, and so does the kernel
  wherever the twin is evaluated.
* **Spelling at the call site.** `T.raw` states its `Nat` terms in raw spelling. A caller that
  builds arguments as `Expr`s should build the same spelling (`Nat.mul`, `Nat.add x 1`, raw
  literals); a different one still type-checks, by unfolding, only slower.
* **A handwritten twin.** A constant has a twin when `c.raw_def : c.raw = c` exists: twins are
  found by this name, not through a registry. So declaring `c.raw` and `c.raw_def` by hand makes
  the tagged definitions that call `c` call `c.raw`. The library itself declares the twins of
  the listed core functions under these names (`List.foldl.raw`, …).
* **Warnings.** The attribute warns when a twin, or a Boolean check, keeps a `decide`, `if` or
  `match` it could not convert, and when it calls a recursive function without a twin.
  `set_option kernel_reduce.leftovers false` turns these warnings off.

  ```lean
  @[kernel_reduce] def intClose (x y : Int) : Bool := x ≤ y + 3
  -- warning: kernel_reduce: `intClose.raw` keeps terms that the kernel evaluates by unfolding
  -- instances, matchers or `Decidable` values, which is slow:
  --   decide (x ≤ y + 3)
  ```
* **Axioms.** The generated declarations add `propext` and `Quot.sound` at most to the axioms of
  the declaration they are generated from. (From Lean 4.37 a definition by well-founded recursion
  depends on `Classical.choice`, and so does its twin, whose base case is the definition.)
  Evaluating a twin by `Eq.refl`, `kernel_decide` or `decide +kernel` adds none.

## Limits

* Recursion that gets the twin of the compiled term, with a warning: mutual and nested types,
  reflexive constructors, indexed families, a case that uses results deeper than its immediate
  subterms (`fib`, `| a :: _ :: l => … f l`), well-founded recursion over a measure that is not a
  `Nat`.
* A match on a `Nat` literal other than through `0`/`n + 1` patterns, on a string or on a
  character is left as a matcher.
* `Eq.refl true` is first checked by the elaborator, which gives up after about 300 steps of a
  loop (`maxRecDepth`). Use `by kernel_decide` for a long check: 10⁵ steps take 0.4 s, 3·10⁶ take
  21 s.
* The instances of other types than `Nat` and `Bool` are not unfolded, so `l₁ ++ l₂` on lists
  stays `HAppend.hAppend …` and does not call `List.append.raw`; write `List.append l₁ l₂`.
* A generic function defined by well-founded recursion is not specialised at `Nat`.
* An unpacked Boolean check of a theorem grows by the body of each generic twin unfolded in it;
  use `pack` for such theorems.
* A match on several discriminants is duplicated once per constructor at each level, so its twin
  grows as its case tree does.
* The twins are not compiled. Compiled code that mentions `f.raw` runs `f` (the two are equal);
  `T.ok` and the twin of a `noncomputable` function are `noncomputable`.

## Future work

None of this is implemented; a definition over these types is left as written.

* **`Int`.** Unfold the `Int` instances, generate twins of core's `Int` functions, and use Boolean
  comparisons instead of `Int.decLe`. Only core Lean is needed. An early measurement on one check
  had a handwritten term of that shape 3.4 to 4.7 times faster than notation.
* **`Fin n`, `UInt64`, `BitVec w`.** Natural numbers with a bound; the same treatment would
  apply. Not measured.
* **`Rat`.** Core's `Rat` runs a gcd in every operation. The fast form represents a rational by
  naturals and changes the type of the function, so the result is not a twin `f.raw = f` but a new
  function with a theorem relating the two. That belongs in a separate package built on this one.
