module

public import KernelReduce
public import KernelReduceTest.Imports.Lib

/-!
Import situation: one side of three diamonds, `Imports.B` the other; `Imports.Use` (a `module`)
and `Imports.UsePlain` (a plain file) import both.

* `@[kernel_reduce!]` reaches `List.erase` and three functions of `Imports.Lib`
  (structural, well-founded, through an auxiliary definition), each under a name that contains
  this module's; `Imports.B` reaches the same ones under its own.
* `kernel_decide` realizes the shared conversion lemma for `x0 * x1 ≤ x2`, as `Imports.B` does.
* `kernel_decide` on `sqp x0 ≤ x1` where `sqp` has no twin; in `Imports.B` it has one, so the two
  lemmas state different things and must have different names.
-/

@[expose] public section

namespace KernelReduceTest.Imports.A

#guard_msgs in
@[kernel_reduce!] def erasedA (l : List Nat) : Nat := (l.erase 0).length + 1

#guard_msgs in
@[kernel_reduce!] def recA (l : List Nat) (n : Nat) : Nat :=
  Lib.sumSq l + Lib.halvings n + Lib.sumTo l

end KernelReduceTest.Imports.A

end

public section

namespace KernelReduceTest.Imports.A

theorem leA : 2 * 3 ≤ 12 := by kernel_decide

theorem sqpLeA : Lib.sqp 3 ≤ 12 := by kernel_decide

end KernelReduceTest.Imports.A

end
