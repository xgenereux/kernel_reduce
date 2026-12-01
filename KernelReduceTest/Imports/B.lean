module

public import KernelReduce
public import KernelReduceTest.Imports.Lib
public import KernelReduceTest.Imports.LibTwin

/-!
Import situation: the other side of the three diamonds of `Imports.A` (see there). Here `sqp` has
its twin, from `Imports.LibTwin`.
-/

@[expose] public section

namespace KernelReduceTest.Imports.B

@[kernel_reduce!] def erasedB (l : List Nat) : Nat := (l.erase 0).length + 1

@[kernel_reduce!] def recB (l : List Nat) (n : Nat) : Nat :=
  Lib.sumSq l + Lib.halvings n + Lib.sumTo l

end KernelReduceTest.Imports.B

end

public section

namespace KernelReduceTest.Imports.B

theorem leB : 2 * 3 ≤ 12 := by kernel_decide

theorem sqpLeB : Lib.sqp 3 ≤ 12 := by kernel_decide

end KernelReduceTest.Imports.B

end
