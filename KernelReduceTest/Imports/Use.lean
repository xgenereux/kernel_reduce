module

public import KernelReduceTest.Reach
public import KernelReduceTest.Recursion
public import KernelReduceTest.Imports.A
public import KernelReduceTest.Imports.B

/-!
Import situation: a `module` that imports the two sides of the diamonds of `Imports.A` and
`Imports.B`, and `KernelReduceTest.Reach`, which reaches `List.erase` a third time. The twins of
those modules, seen from here: each reached twin comes with `raw_eq` and `raw_def`, and the kernel
evaluates the twins (`Eq.refl`, no `decide`). Also a few twins of `KernelReduceTest.Recursion`
that are generated for auxiliary definitions, evaluated from another module.
-/

public section
open KernelReduceTest.Reach KernelReduceTest.Imports.A KernelReduceTest.Imports.B

/-- every twin comes with `f.raw_eq : ∀ xs, f.raw xs = f xs` and `f.raw_def : f.raw = f` -/
macro "#twins " f:ident : command =>
  `(example := @$(Lean.mkIdent (f.getId ++ `raw_eq))
    example : @$(Lean.mkIdent (f.getId ++ `raw)) = @$f := @$(Lean.mkIdent (f.getId ++ `raw_def)))

/-! ### Two modules reached `List.erase`, each under its own name -/

example : erasedA.raw [0, 1, 2] = 3 := Eq.refl _
example : erasedB.raw [0, 1, 2] = 3 := Eq.refl _
example : recA.raw [1, 2, 3] 1024 = 30 := Eq.refl _
example : recB.raw [1, 2, 3] 1024 = 30 := Eq.refl _
example : @KernelReduce.Reach.KernelReduceTest.Imports.A.List.erase.raw = @List.erase :=
  KernelReduce.Reach.KernelReduceTest.Imports.A.List.erase.raw_def
example : @KernelReduce.Reach.KernelReduceTest.Imports.B.List.erase.raw = @List.erase :=
  KernelReduce.Reach.KernelReduceTest.Imports.B.List.erase.raw_def

/-! ### `KernelReduceTest.Reach` -/

#twins gcdLcm
#twins ends3
#twins viaSumSq
#twins viaHalvings
#twins viaLocal
#twins localErase
#twins erase1
#twins erase2
#twins halvErase
#twins viaFibPlus
#twins viaEvenW
#twins pubLk
#twins List.isSuffixOf
#twins KernelReduceTest.Imports.Lib.lenSq

-- `Nat.gcd` stays the kernel's, and the twin of `Nat.lcm` calls it: instant on numbers of 190
-- digits
example : gcdLcm.raw
    3787456758105054210477287745506660827944386585554236229418623995181170023389278255079576841615719052349504662971523420704431497226780260454297172786709556256721623826130342579478443589632
    13944156602510523416463735259136000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 =
    29190465363560944444080883861177235685611227282528267031793135791065636986126392486501184046366482942018360438870827164400173557652222585602048000000000000000000000000000000000000000000000000000000000000000000000000001809251394333065553493296640760748560207343510400633813116524750123642650624 :=
  Eq.refl _

example : ends3.raw [1, 2, 3] = true := Eq.refl _
example : ends3.raw [1, 3, 4] = false := Eq.refl _
example : viaSumSq.raw [1, 2, 3] = 15 := Eq.refl _
example : viaHalvings.raw 1024 = 11 := Eq.refl _
example : viaLocal.raw [0, 1, 2] = 10 := Eq.refl _
example : localErase.raw [0, 1, 2] = 5 := Eq.refl _
example : erase1.raw [0, 1, 2] = 3 := Eq.refl _
example : erase2.raw [0, -1, 2] = 4 := Eq.refl _
example : erase3.raw [0, -1, 2] = 5 := Eq.refl _
example : halvErase.raw [0, 1, 2] 1024 = 12 := Eq.refl _
example : viaFibPlus.raw 10 = 112 := Eq.refl _
example : viaEven.raw 4 = false := Eq.refl _
example : viaEvenW.raw 4 = false := Eq.refl _
example : List.isSuffixOf.raw [2, 3] [1, 2, 3] = true := Eq.refl _
example : KernelReduceTest.Imports.Lib.lenSq.raw [1, 2, 3] = 9 := Eq.refl _
-- reached first from a private declaration
example : pubLk.raw [(1, 5), (3, 7), (3, 8)] = 8 := Eq.refl _

-- the Boolean checks of the theorems, by evaluation
example :
    List.length.raw (KernelReduce.Reach.KernelReduceTest.Reach.List.erase.raw [0, 1] 0) < 11 :=
  eraseLe.raw [0, 1] (Eq.refl true)
example : KernelReduceTest.Imports.Lib.sumSq [1, 2] < 101 := sqLe.raw [1, 2] (Eq.refl true)
example : KernelReduceTest.Imports.Lib.countZeros [0, 1] ≤ 3 :=
  zerosKept.raw [0, 1] 1 rfl (Eq.refl true)

/-! ### `kernel_decide`: the lemma for `x0 * x1 ≤ x2`, realized on both sides, used again -/

namespace KernelReduceTest.Imports.Use

theorem leC : 2 * 5 ≤ 12 := by kernel_decide

example : 3 ≤ 12 ∧ 2 * 3 ≤ 12 := ⟨by kernel_decide, leA⟩

end KernelReduceTest.Imports.Use

/-! ### `kernel_decide`: the lemmas for `sqp x0 ≤ x1`, with and without the twin

They state different things and have different names. The shape is used again here, where `sqp`
has its twin. -/

namespace KernelReduceTest.Imports.Use

open KernelReduceTest.Imports.Lib

/--
trace: [kernel_reduce.kernel_decide] shared: ∀ (x0 x1 : Nat),
      (sqp.raw x0).ble x1 = true → sqp (OfNat.ofNat x0) ≤ OfNat.ofNat x1
-/
#guard_msgs in
set_option trace.kernel_reduce.kernel_decide true in
theorem sqpLeC : sqp 2 ≤ 12 := by kernel_decide

example : sqp 3 ≤ 12 ∧ sqp 3 ≤ 12 ∧ sqp 2 ≤ 12 := ⟨sqpLeA, sqpLeB, sqpLeC⟩

end KernelReduceTest.Imports.Use

/-! ### Twins of auxiliary definitions of `KernelReduceTest.Recursion`, from another module -/

open KernelReduceTest in
-- a `where` auxiliary, a fuel recursion, a step passed as a continuation
example : total.raw [1, 2, 3] = 6 ∧ lenWF.raw [1, 2, 3] = 3 ∧
    lockstep.raw 3 wit3 tab3 0 0 73 0 = true := ⟨Eq.refl _, Eq.refl _, Eq.refl _⟩
