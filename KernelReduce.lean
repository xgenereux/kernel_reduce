module

public import KernelReduce.Attr
public import KernelReduce.Core
public import KernelReduce.Tactic

/-!
# Kernel-friendly twins, generated

`@[kernel_reduce]` generates the twin of a definition or theorem statement in the kernel's own
spelling (`Nat.add`, `Nat.ble`, raw literals, `Bool.rec`, `Nat.rec`), and `kernel_decide` proves a
decidable proposition by evaluating that spelling in the kernel. What they do for a user is in
`README.md` and `docs/Reference.md`; this is a map of the implementation.

`rawify` (`KernelReduce.Rawify`) converts a term and proves the conversion. `redirect` replaces
each constant that has a twin (`c.raw_def : c.raw = c` exists) by the twin, and `unfoldTwins`
unfolds in place the generic twins called at `Nat`/`Bool` instances, so that their class
operations are converted too. Then `Simp`, with the lemmas of `KernelReduce.Lemmas` (comparisons
to `Nat.ble`/`Nat.beq`, `if` to `cond`, bounded quantifiers to recursors) and `splitMatch?`
(matches to recursors), alternates with definitional passes (`Nat`/`Bool` instance projections
unfolded, `cond`, `&&`, `||`, `!` to `Bool.rec`).

A recursive definition is first rewritten as a recursor application, `f.direct` with
`f.direct_eq` (`KernelReduce.Def`): structural recursion becomes `T.rec`, well-founded recursion
over a `Nat` measure becomes recursion on fuel. Otherwise the twin is that of the compiled term,
and the attribute warns. On a theorem (`KernelReduce.Thm`) each decidable hypothesis in the kernel
fragment becomes a Boolean check `b = true`, which `pack` merges into `T.ok … = true`.

`@[kernel_reduce!]` (`KernelReduce.Attr`) first generates the twins of the functions the twin calls
that have none and run a compiled recursion, rolling back and generating again until no new callee
is reached. `kernel_decide` (`KernelReduce.Tactic`) abstracts the literals of the goal, proves the
conversion once per shape as a lemma over variables, and checks the raw Boolean at the literals in
the kernel.

## Files

* `KernelReduce.Lemmas`: the lemmas the generated proofs cite.
* `KernelReduce.Rawify`: a term to its kernel spelling, with a proof; matches to recursors;
  the leftover warning.
* `KernelReduce.Def`: twins of definitions; recursion.
* `KernelReduce.Thm`: twins of theorem statements; packing.
* `KernelReduce.Attr`: the attribute, and `@[kernel_reduce!]`.
* `KernelReduce.Tactic`: the tactic `kernel_decide`.
* `KernelReduce.Core`: twins of core functions (`List.foldl`, `List.length`, `Option.map`, …),
  and the rule that admits them.
-/
