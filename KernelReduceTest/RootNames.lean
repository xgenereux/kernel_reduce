import KernelReduce

/-!
The syntax kinds of the attribute and of the tactic are `KernelReduce.kernel_reduce` and
`KernelReduce.kernelDecide`, so the root names `kernel_reduce` and `kernelDecide` are free; the
attribute and the tactic work next to declarations of those names. A plain file, so that the
declarations are public root names.
-/

def kernel_reduce : Nat := 5

def kernelDecide : Nat := 6

@[kernel_reduce] def underRoot (a : Nat) : Bool := a ≤ kernel_reduce + kernelDecide

/--
info: def underRoot.raw : Nat → Bool :=
fun a => a.ble (kernel_reduce.add kernelDecide)
-/
#guard_msgs in
#print underRoot.raw

@[kernel_reduce!] def underRootB (l : List Nat) : Nat := (l.erase kernel_reduce).length

attribute [kernel_reduce] Nat.add_comm

example : underRoot.raw 11 = true := by kernel_decide
example : underRootB.raw [5, 6] = 1 := by kernel_decide
example : kernel_reduce + kernelDecide = 11 := by kernel_decide
