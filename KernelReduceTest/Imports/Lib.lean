module

public import KernelReduce

/-!
Import situation: untagged functions of another module, as library functions are. `Reach`,
`Imports.A` and `Imports.B` reach them; `sqp` is the function without a twin of `kernel_decide`'s
second diamond (`Imports.A` sees it as it is, `Imports.B` also imports `Imports.LibTwin`, which
gives it a twin).
-/

@[expose] public section

namespace KernelReduceTest.Imports.Lib

/-- structural recursion over a list: gets a direct recursion -/
def sumSq : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + sumSq xs

/-- the recursion is in an auxiliary definition, `sumTo.go` -/
def sumTo (l : List Nat) : Nat := go l 0
where
  go : List Nat → Nat → Nat
    | [], acc => acc
    | x :: xs, acc => go xs (acc + x)

/-- not recursive, calls `sumSq` -/
def sumSqPlus (l : List Nat) (k : Nat) : Nat := sumSq l + k

/-- well-founded recursion over a `Nat` measure: gets fuel -/
def halvings (n : Nat) : Nat := if n ≤ 1 then 0 else halvings (n / 2) + 1
termination_by n
decreasing_by omega

/-- uses the results two levels down: no direct recursion -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- not recursive, calls `fib` -/
def fibPlus (n : Nat) : Nat := fib n + 1

/-- structural recursion, for a hypothesis that stays a proposition -/
def countZeros : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = 0 then 1 else 0) + countZeros xs

/-- structural recursion, called by `lenSq` only -/
def len : List Nat → Nat
  | [] => 0
  | _ :: xs => len xs + 1

/-- not recursive, calls `len`; tagged in `KernelReduceTest.Reach` -/
def lenSq (l : List Nat) : Nat := len l * len l

-- mutual structural recursion: no direct recursion
mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

-- mutual well-founded recursion over a `Nat` measure, compiled to one function `evenW._mutual`
-- that both call
mutual
def evenW (n : Nat) : Bool := if n = 0 then true else oddW (n - 1)
termination_by n
def oddW (n : Nat) : Bool := if n = 0 then false else evenW (n - 1)
termination_by n
end

/-- no twin here; `Imports.LibTwin` gives it one -/
def sqp (n : Nat) : Nat := n * n + 1

end KernelReduceTest.Imports.Lib

end
