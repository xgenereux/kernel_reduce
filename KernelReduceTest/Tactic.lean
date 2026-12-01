module

public import KernelReduce

/-!
The tactic `kernel_decide`: a theorem cited with its hypotheses proved by the tactic, for several
shapes of hypothesis, at small and 30-digit literals; a long check; the errors; the `b = true` form
on `T.raw`; one conversion lemma for two uses of the same shape; the axioms.
-/

public section

namespace KernelReduceTest.Tactic

@[expose, kernel_reduce] def sq (n : Nat) : Nat := n * n

set_option linter.unusedVariables false in
theorem shapes (a b c : Nat) (l : List Nat) (h₁ : 2 * a ≤ b) (h₂ : a < b) (h₃ : a + b = c)
    (h₄ : a ∣ c) (h₅ : a ≤ b ∧ b ≤ c) (h₆ : ∀ i < 40, i * a ≤ b * b) (h₇ : min a b ≤ max b c)
    (h₈ : sq a ≤ c * c) (h₉ : l.all (· < c) = true) : a ≤ c :=
  Nat.le_trans h₅.1 h₅.2

theorem shapes_small : 3 ≤ 15 :=
  shapes 3 12 15 [1, 2, 3] (by kernel_decide) (by kernel_decide) (by kernel_decide)
    (by kernel_decide) (by kernel_decide) (by kernel_decide) (by kernel_decide)
    (by kernel_decide) (by kernel_decide)

theorem shapes_big :
    123456789012345678901234567890 ≤ 370370367037037036703703703670 :=
  shapes 123456789012345678901234567890 246913578024691357802469135780
    370370367037037036703703703670 [123456789012345678901234567890, 5]
    (by kernel_decide) (by kernel_decide) (by kernel_decide) (by kernel_decide)
    (by kernel_decide) (by kernel_decide) (by kernel_decide) (by kernel_decide)
    (by kernel_decide)

/-- info: 'KernelReduceTest.Tactic.shapes_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms shapes_small

/-! ### A long check -/

@[kernel_reduce] theorem long (n : Nat) (h : ∀ i < 3000, i * i ≤ n) : 2999 * 2999 ≤ n :=
  h 2999 (by omega)

example : 2999 * 2999 ≤ 9000000 := long 9000000 (by kernel_decide)
example : 2999 * 2999 ≤ 9000000 := long.raw 9000000 (by kernel_decide)
-- `Eq.refl true` goes through the elaborator's `isDefEq` first, which gives up
/--
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
example : 2999 * 2999 ≤ 9000000 := long.raw 9000000 (Eq.refl true)
-- `decide +kernel` unfolds the `Decidable` instance of the bounded quantifier, which recurses
/--
error: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
-/
#guard_msgs in
example : 2999 * 2999 ≤ 9000000 := long 9000000 (by decide +kernel)

/-! ### The `b = true` form, on `T.raw` -/

@[kernel_reduce] theorem half_le (a b : Nat) (h : 2 * a ≤ b) : a ≤ b := by omega

example : 21 ≤ 50 := half_le.raw 21 50 (by kernel_decide)

-- a check in kernel spelling is not converted: it goes to the kernel as it is
/--
trace: [kernel_reduce.kernel_decide] direct: (Nat.mul 2 21).ble 50 = true
-/
#guard_msgs in
set_option trace.kernel_reduce.kernel_decide true in
example : Nat.ble (Nat.mul 2 21) 50 = true := by kernel_decide

-- a Boolean that is not in kernel spelling is converted like any other goal
/--
trace: [kernel_reduce.kernel_decide] shared: ∀ (x0 x1 x2 : Nat),
      (x0.mul x1).ble x2 = true → decide (OfNat.ofNat x0 * OfNat.ofNat x1 ≤ OfNat.ofNat x2) = true
-/
#guard_msgs in
set_option trace.kernel_reduce.kernel_decide true in
example : decide (2 * 21 ≤ 50) = true := by kernel_decide

/--
error: kernel_decide: the proposition
  (Nat.mul 2 21).ble 40 = true
is false: the kernel evaluated its check to `false`
-/
#guard_msgs in
example : Nat.ble (Nat.mul 2 21) 40 = true := by kernel_decide

/-! ### One conversion lemma for two uses of the same shape -/

-- (`KernelReduceTest.Plain` counts the lemmas such proofs cite)
theorem twice : 3 ≤ 12 ∧ 5 ≤ 11 :=
  ⟨half_le 3 12 (by kernel_decide), half_le 5 11 (by kernel_decide)⟩

/-! ### A function of this module: one lemma per declaration -/

-- `sq.raw` is declared here, so the lemma cannot be realized after the imports
/--
trace: [kernel_reduce.kernel_decide] added: ∀ (x0 x1 : Nat), (sq.raw x0).ble x1 = true → sq (OfNat.ofNat x0) ≤ OfNat.ofNat x1
---
trace: [kernel_reduce.kernel_decide] reused: ∀ (x0 x1 : Nat), (sq.raw x0).ble x1 = true → sq (OfNat.ofNat x0) ≤ OfNat.ofNat x1
-/
#guard_msgs in
set_option trace.kernel_reduce.kernel_decide true in
theorem sq_twice : sq 3 ≤ 10 ∧ sq 2 ≤ 10 := ⟨by kernel_decide, by kernel_decide⟩

/-! ### Abstraction -/

-- a list literal of 32 elements or more elaborates to a tree of `let`s; it is one variable
/--
trace: [kernel_reduce.kernel_decide] shared: ∀ (x0 : List Nat) (x1 : Nat),
      (List.all.raw x0 fun x => x.succ.ble x1) = true → (x0.all fun x => decide (x < OfNat.ofNat x1)) = true
-/
#guard_msgs in
set_option trace.kernel_reduce.kernel_decide true in
example : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39].all (· < 40) = true := by
  kernel_decide

-- `3 : Fin 5` needs `NeZero 5`, whose proof mentions `4`: the `5` and the `4` stay literals
/--
trace: [kernel_reduce.kernel_decide] shared: ∀ (x1 : Nat), (↑(OfNat.ofNat x1)).ble 4 = true → ↑(OfNat.ofNat x1) ≤ 4
-/
#guard_msgs in
set_option trace.kernel_reduce.kernel_decide true in
example : (3 : Fin 5).val ≤ 4 := by kernel_decide

-- a universe parameter
/--
trace: [kernel_reduce.kernel_decide] shared: ∀ (x0 : Nat) (x1 : ULift.{u, 0} Nat),
      Eq.{1} ((List.length.raw.{u} (List.replicate.raw.{u} x0 x1)).ble x0) true →
        LE.le.{0} (List.length.{u} (List.replicate.{u} (OfNat.ofNat.{0} x0) x1)) (OfNat.ofNat.{0} x0)
-/
#guard_msgs in
universe u in
set_option pp.universes true in
set_option trace.kernel_reduce.kernel_decide true in
theorem lifted : (List.replicate 3 (ULift.up.{u} 2)).length ≤ 3 := by kernel_decide

-- a local definition is unfolded
example : True := by
  let n := 5
  have : 2 * n ≤ 12 := by kernel_decide
  trivial

/-! ### Errors -/

/--
error: kernel_decide: the proposition
  2 * 7 ≤ 12
is false: the kernel evaluated its check to `false`
-/
#guard_msgs in
example : 7 ≤ 12 := half_le 7 12 (by kernel_decide)

/--
error: kernel_decide: the check of the proposition
  2 * n ≤ 12
could not be evaluated: it mentions the local variable `n`
-/
#guard_msgs in
example (n : Nat) : n ≤ 12 := half_le n 12 (by kernel_decide)

/--
error: kernel_decide: the proposition
  2 * 3 ≤ 12
is outside the kernel fragment: its conversion keeps terms that the kernel evaluates by unfolding instances or `Decidable` values:
  decide (2 * 3 ≤ 12)
`decide +kernel` evaluates the `Decidable` instance of the proposition as it is.
-/
#guard_msgs in
example : (2 : Int) * 3 ≤ 12 := by kernel_decide

/--
error: kernel_decide: the goal
  Nat
is not a proposition
-/
#guard_msgs in
example : Nat := by kernel_decide

/--
error: kernel_decide: the proposition
  ∀ (n : Nat), n + 0 = n
is not decidable: there is no `Decidable` instance for it
-/
#guard_msgs in
example : ∀ n : Nat, n + 0 = n := by kernel_decide

/-! ### A function without a twin -/

@[expose] def total : List Nat → Nat
  | [] => 0
  | x :: l => x + total l

/--
warning: kernel_decide: the check calls functions that have no twin and that the kernel evaluates by their compiled recursion, which is slow: `KernelReduceTest.Tactic.total`. `attribute [kernel_reduce] KernelReduceTest.Tactic.total` before this declaration generates their twins.
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs in
example : total [1, 2, 3] ≤ 6 := by kernel_decide

set_option kernel_reduce.leftovers false in
example : total [1, 2, 3] ≤ 6 := by kernel_decide

-- a match on a string stays a matcher
/--
warning: kernel_decide: the check keeps terms that the kernel evaluates by unfolding instances, matchers or `Decidable` values, which is slow:
  match "a" with
  | "a" => 1
  | x => 2
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs in
example : (match "a" with | "a" => 1 | _ => 2) ≤ 3 := by kernel_decide

end KernelReduceTest.Tactic

end
