module

public import KernelReduce

/-!
The errors of `@[kernel_reduce]`: declarations it cannot or will not convert, options in the wrong
place, and a body that a `module` does not expose. Everything is in a `public section` (not
`@[expose]`), except the last case.
-/

public section

namespace KernelReduceTest.Errors

/-! ### Options on a definition -/

/-- error: kernel_reduce: `pack` and `keep` are for theorems, and `KernelReduceTest.Errors.keepDef` is not one -/
#guard_msgs in
@[kernel_reduce keep h] def keepDef (a : Nat) : Nat := a + 1

-- `kernel_reduce!` gives the errors of `kernel_reduce` (they are raised before it reaches anything)
/--
error: kernel_reduce: `pack` and `keep` are for theorems, and `KernelReduceTest.Errors.packDefB` is not
one
-/
#guard_msgs in
@[kernel_reduce! pack] def packDefB (a : Nat) : Nat := a + 1

/-! ### `keep` names that are not hypotheses -/

/-- error: kernel_reduce: `keep hQ`: `KernelReduceTest.Errors.badName` has no hypothesis named `hQ` -/
#guard_msgs in
@[kernel_reduce keep hP hQ] theorem badName (N m P : Nat) (hP : N ^ m = P) : P = N ^ m := hP.symm

/-- error: kernel_reduce: `keep N`: `N` is not a hypothesis of `KernelReduceTest.Errors.notHyp` -/
#guard_msgs in
@[kernel_reduce pack keep N] theorem notHyp (N m P : Nat) (hP : N ^ m = P) : P = N ^ m := hP.symm

/-! ### Declarations without a body to convert -/

/-- error: kernel_reduce: `KernelReduceTest.Errors.loop` is `opaque` or `partial`: it has no body for the kernel to unfold -/
#guard_msgs in
@[kernel_reduce] partial def loop (a : Nat) : Nat := loop (a + 1)

/-- error: kernel_reduce: `KernelReduceTest.Errors.opq` is `opaque` or `partial`: it has no body for the kernel to unfold -/
#guard_msgs in
@[kernel_reduce] opaque opq : Nat → Nat

/-- error: kernel_reduce: `KernelReduceTest.Errors.uns` is `unsafe` -/
#guard_msgs in
@[kernel_reduce] unsafe def uns (a : Nat) : Nat := a + 1

/-- error: kernel_reduce: `KernelReduceTest.Errors.Ind` is neither a definition nor a theorem -/
#guard_msgs in
@[kernel_reduce] inductive Ind : Type
  | a

/-! A definition of an imported `module` that does not expose its body -/

/--
error: kernel_reduce: the body of `Nat.digitChar` is not exposed to this module. Its twin unfolds it, and so does the kernel wherever the twin is evaluated: `Nat.digitChar` needs `@[expose]` where it is defined
-/
#guard_msgs in
attribute [kernel_reduce] Nat.digitChar

/-! ### Scope of the attribute -/

/-- error: kernel_reduce: the attribute cannot be `local` or `scoped` -/
#guard_msgs in
@[local kernel_reduce] def loc (a : Nat) : Nat := a + 1

/--
error: kernel_reduce: the attribute cannot be `local` or `scoped`
-/
#guard_msgs in
@[scoped kernel_reduce!] def scopedB (a : Nat) : Nat := a + 1

/-! ### Bodies in the public scope of a module -/

/-- error: kernel_reduce: the body of `KernelReduceTest.Errors.hidden` is not exposed. Its twin unfolds it, and so does the kernel wherever the twin is evaluated: mark `KernelReduceTest.Errors.hidden` with `@[expose]` -/
#guard_msgs in
@[kernel_reduce] def hidden (a b : Nat) : Bool := a * 2 ≤ b + 1

@[expose, kernel_reduce] def shown (a b : Nat) : Bool := a * 2 ≤ b + 1

example : shown.raw 1 2 = true := Eq.refl true

/-! ### The name of the twin is taken -/

def Taken.raw : Nat := 3

/--
error: kernel_reduce: `KernelReduceTest.Errors.Taken.raw` already exists and is not a twin of `KernelReduceTest.Errors.Taken` (there is no `KernelReduceTest.Errors.Taken.raw_def`): the twin would take that name
-/
#guard_msgs in
@[expose, kernel_reduce] def Taken (n : Nat) : Nat := n + 1

end KernelReduceTest.Errors

end

/-! ### A private declaration -/

-- outside the `public section` the declaration is private; the message shows the name as written
/-- error: kernel_reduce: `pack` and `keep` are for theorems, and `privDef` is not one -/
#guard_msgs in
@[kernel_reduce pack] def privDef (a : Nat) : Nat := a + 1
