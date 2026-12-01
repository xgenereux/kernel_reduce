import KernelReduceTest.Imports.A
import KernelReduceTest.Imports.B

/-!
Import situation: a file that is not a `module` imports the two sides of the diamonds of
`Imports.A` and `Imports.B`: two modules that both reached `List.erase`, both realized the
`kernel_decide` lemma for `x0 * x1 ≤ x2`, and realized differently named lemmas for
`sqp x0 ≤ x1`.
-/

open KernelReduceTest.Imports.A KernelReduceTest.Imports.B

example : erasedA.raw [0, 1, 2] = 3 := Eq.refl _
example : erasedB.raw [0, 1, 2] = 3 := Eq.refl _
example : recA.raw [1, 2, 3] 1024 = 30 := Eq.refl _
example : recB.raw [1, 2, 3] 1024 = 30 := Eq.refl _

-- and reaches it a third time, under its own name
@[kernel_reduce!] def erasedPlain (l : List Nat) : Nat := (l.erase 0).length + 2

-- at `Nat` the twin of `List.erase` is unfolded in `erasedPlain.raw`; it was reached all the same
/--
info: def KernelReduce.Reach.KernelReduceTest.Imports.UsePlain.List.erase.raw.{u_1} : {α : Type u_1} →
  [BEq α] → List α → α → List α :=
fun {α} [BEq α] x x_1 =>
  List.rec (motive := fun x => α → List α) (fun x => [])
    (fun head tail tail_ih x => Bool.rec (head :: tail_ih x) tail (head == x)) x x_1
-/
#guard_msgs in
#print KernelReduce.Reach.KernelReduceTest.Imports.UsePlain.List.erase.raw

example : erasedPlain.raw [0, 1, 2] = 4 := Eq.refl _

/-! ### `kernel_decide`: the two diamonds -/

namespace KernelReduceTest.Imports.UsePlain

theorem le : 2 * 5 ≤ 12 := by kernel_decide

example : 2 * 3 ≤ 12 ∧ 2 * 3 ≤ 12 := ⟨leA, leB⟩

theorem sqpLePlain : Lib.sqp 2 ≤ 12 := by kernel_decide

example : Lib.sqp 3 ≤ 12 ∧ Lib.sqp 3 ≤ 12 ∧ Lib.sqp 2 ≤ 12 := ⟨sqpLeA, sqpLeB, sqpLePlain⟩

end KernelReduceTest.Imports.UsePlain
