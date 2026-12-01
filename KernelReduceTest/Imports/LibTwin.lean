module

public import KernelReduce
public import KernelReduceTest.Imports.Lib

/-!
Import situation: the twin of `sqp` (`KernelReduceTest.Imports.Lib`) in a module of its own, which
`Imports.B` imports and `Imports.A` does not. (Declared in the module that uses it, the twin would
send `kernel_decide` to its per-declaration lemmas instead of the shared ones.)
-/

@[expose] public section

attribute [kernel_reduce] KernelReduceTest.Imports.Lib.sqp

end
