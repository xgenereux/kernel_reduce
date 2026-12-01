import KernelReduce

/-!
A file that is not a `module`: `@[kernel_reduce]` on a definition and a theorem, their twins and
their evaluation in the kernel; then `kernel_decide`: a theorem cited with its hypotheses proved by
the tactic, and the conversion lemmas and checks the proofs cite, within one theorem and across
theorems. (This file must not import a module that already realized one of those lemmas.)
-/

namespace KernelReduceTest.Plain

@[kernel_reduce] def within (a b d : Nat) : Bool := a ≤ b + d && b ≤ a + d

@[kernel_reduce] theorem le_of_within (a b d : Nat) (h : within a b d = true) (hd : d ≤ 1) :
    a ≤ b + 1 := by
  simp only [within, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/--
info: def KernelReduceTest.Plain.within.raw : Nat → Nat → Nat → Bool :=
fun a b d => Bool.rec false (b.ble (a.add d)) (a.ble (b.add d))
-/
#guard_msgs in
set_option pp.natLit true in
#print within.raw

example : within.raw 5 6 1 = true := Eq.refl true

theorem t : Nat.le 6 (Nat.add 5 1) := le_of_within.raw 6 5 1 (Eq.refl true) (Eq.refl true)

/-! The twins of `KernelReduce.Core`, outside a `module` -/

@[kernel_reduce] def sumSmall (l : List Nat) : Bool := l.all (· ≤ 10) && l.foldl (· + ·) 0 ≤ 20

example : sumSmall.raw [1, 5, 10] = true := Eq.refl true
example : List.length.raw [1, 2, 3] = 3 := Eq.refl 3

/-! Compiled code that mentions a twin runs the function; `T.ok` is for the kernel only. -/

/-- info: (true, false) -/
#guard_msgs in
#eval (sumSmall.raw [1, 2, 3], sumSmall.raw [30])

def viaTwin (l : List Nat) : Bool := sumSmall.raw l

/-- info: false -/
#guard_msgs in
#eval viaTwin [30]

@[kernel_reduce pack] theorem packed (a b : Nat) (h₁ : a ≤ b) (h₂ : b ≤ a + 3) : b - a ≤ 3 := by
  omega

/--
error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'packed.ok', which is 'noncomputable'
-/
#guard_msgs in
#eval packed.ok 1 2

end KernelReduceTest.Plain

/-! ### `kernel_decide` -/

namespace KernelReduceTest.Plain

theorem between (a b c : Nat) (h₁ : a ≤ b) (h₂ : b < c) (_h₃ : ∀ i < c, i % 7 < 7) : a < c :=
  Nat.lt_of_le_of_lt h₁ h₂

/-- `3 ≤ 5` and `4 ≤ 4` are two shapes (`x0 ≤ x1`, `x0 ≤ x0`: the same value is the same
variable); `5 < 9` and `4 < 9` one; the two quantifiers are the same check. -/
theorem uses : 3 < 9 ∧ 4 < 9 :=
  ⟨between 3 5 9 (by kernel_decide) (by kernel_decide) (by kernel_decide),
    between 4 4 9 (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩

/-- The distinct constants that the proofs of `decls` cite and whose names contain `part`. -/
def cited (decls : List Lean.Name) (part : String) : Lean.CoreM Nat := do
  let mut found : Lean.NameSet := {}
  for d in decls do
    let some v := (← Lean.getConstInfo d).value? (allowOpaque := true) | continue
    for c in v.getUsedConstants do
      if (c.toString.splitOn part).length > 1 then found := found.insert c
  return found.toList.length

-- four conversion lemmas and five checks for six uses
/-- info: (4, 5) -/
#guard_msgs in
#eval return (← cited [``uses] "KernelDecide.conv_", ← cited [``uses] "_kernel_check")

/-! Separate theorems of the same shape, elaborated in parallel or not, share one lemma. -/

theorem sep₁ : 2 * 3 ≤ 12 := by kernel_decide
theorem sep₂ : 2 * 4 ≤ 12 := by kernel_decide
theorem sep₃ : 2 * 5 ≤ 12 := by kernel_decide
set_option Elab.async false in
theorem sep₄ : 2 * 6 ≤ 12 := by kernel_decide
set_option Elab.async false in
theorem sep₅ : 2 * 1 ≤ 12 := by kernel_decide

/-- info: 1 -/
#guard_msgs in
#eval cited [``sep₁, ``sep₂, ``sep₃, ``sep₄, ``sep₅] "KernelDecide.conv_"

/-! `!` leaves the kernel's `Nat` functions alone, called by name too, from a plain file. -/

@[kernel_reduce!] def nativePlain (a b : Nat) : Nat := Nat.gcd a b + Nat.pow a b

/--
info: def KernelReduceTest.Plain.nativePlain.raw : Nat → Nat → Nat :=
fun a b => (a.gcd b).add (a.pow b)
-/
#guard_msgs in
#print nativePlain.raw

end KernelReduceTest.Plain
