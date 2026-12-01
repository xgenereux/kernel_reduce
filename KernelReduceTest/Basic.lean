module

public import KernelReduce

/-!
`@[kernel_reduce]` on non-recursive definitions and on theorems (`pack`, `keep`), and on a few
kinds of declaration besides `def` and `theorem`. The declarations are here;
`KernelReduceTest.BasicUse` looks at the twins from another module and evaluates them.
-/

@[expose] public section

namespace KernelReduceTest

@[kernel_reduce] def absSubLe (XP XN Xd YP YN Yd δn δd : Nat) : Bool :=
  decide ((XP * Yd + YN * Xd) * δd ≤ δn * (Xd * Yd) + (XN * Yd + YP * Xd) * δd) &&
  decide ((YP * Xd + XN * Yd) * δd ≤ δn * (Xd * Yd) + (YN * Xd + XP * Yd) * δd)

@[kernel_reduce] def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

@[kernel_reduce] theorem toy (a b : Nat) (z : Int) (h : a * 2 ≤ b + 1) (hz : z = a) :
    z * 2 ≤ (b + 1 : Nat) := by
  subst hz; exact_mod_cast h

/-- a hypothesis that is not decidable-in-`Nat` still gets its `Nat` subterms normalised -/
@[kernel_reduce] theorem toy2 (a b : Nat) (f : Nat → Int) (h : a ≤ b ∧ b ≤ a)
    (hf : f (a + 1) = 2) : f (b + 1) = 2 := by
  obtain rfl : a = b := Nat.le_antisymm h.1 h.2
  exact hf

@[kernel_reduce pack] theorem toy3 (a b c : Nat) (z : Int) (h₁ : a ≤ b) (hz : z = a)
    (h₂ : b = c) (h₃ : absSubLe a 0 1 c 0 1 0 1 = true) : z ≤ c := by
  subst hz h₂; exact_mod_cast h₁

/-! ### `keep`: named hypotheses stay propositions -/

/-- `hP` is proved by a lemma at the call site, `hN` by evaluation -/
@[kernel_reduce keep hP] theorem powLe (N m P : Nat) (hP : N ^ m = P) (hN : 1 ≤ N) : 1 ≤ P := by
  subst hP; exact Nat.pow_pos hN

/-- two kept hypotheses, one of them mentioning a tagged function, and a Boolean one in between -/
@[kernel_reduce keep hA hB] theorem keep2 (k A B : Nat) (hA : fact (2 * k) = A) (_hk : 1 ≤ k)
    (hB : 2 * k + 1 = B) : A * B = fact (2 * k) * (2 * k + 1) := by
  subst hA hB; rfl

/-- `pack keep`: `hν` (which could not be evaluated: `f` is a variable) is left out of the packed
check, the other three go into it -/
@[kernel_reduce pack keep hν] theorem packKeep (f : Nat → Nat) (a b c ν : Nat) (h₁ : a ≤ b)
    (hν : f (a + 1) = ν) (h₂ : b = c) (h₃ : c ≤ ν) : a ≤ f (a + 1) := by
  subst hν h₂; exact Nat.le_trans h₁ h₃

/-- `keep` on a hypothesis that would not have become a Boolean check anyway changes nothing -/
@[kernel_reduce keep hf] theorem keepNoop (a b : Nat) (f : Nat → Int) (hf : f (a + 1) = 2)
    (h : a = b) : f (b + 1) = 2 := by
  subst h; exact hf

/-! ### More statements -/

universe u

/-- `pack` on a universe-polymorphic statement whose checks mention `x`, of the variable type `α`:
`upack.ok` takes `α`, `f` and `x` -/
@[kernel_reduce pack] theorem upack {α : Type u} (f : α → Nat) (x : α) (h₁ : f x ≤ 3)
    (_h₂ : 1 ≤ f x) : f x * f x ≤ 9 :=
  Nat.mul_le_mul h₁ h₁

/-- a `Prop`-valued definition -/
@[kernel_reduce] def pred (a b : Nat) : Prop := a + 1 ≤ b ∧ b ≤ 2 * a

/-- no hypothesis to convert: only the `Nat` subterms of the conclusion change -/
@[kernel_reduce] theorem noHyp (a b : Nat) : a + 2 * b = 2 * b + a := Nat.add_comm _ _

/-- `pack` with a single check: nothing to merge, no `packOne.ok` -/
@[kernel_reduce pack] theorem packOne (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := Nat.le_succ_of_le h

/-! ### Handwritten twins -/

/-- a constant has a twin when `c.raw_def : c.raw = c` exists, whoever wrote it -/
def slow (a : Nat) : Nat := a + a

def slow.raw (a : Nat) : Nat := Nat.mul 2 a

theorem slow.raw_def : slow.raw = slow := funext fun a => by
  show Nat.mul 2 a = a + a
  exact Nat.two_mul a

/-- the call to `slow` is redirected to `slow.raw` -/
@[kernel_reduce] def useSlow (a : Nat) : Nat := slow a + 1

/-! ### Other kinds of definition -/

@[kernel_reduce] abbrev dbl (a : Nat) : Nat := 2 * a + 1

class Bump (α : Type) where
  bump : α → α

@[kernel_reduce] instance bumpNat : Bump Nat := ⟨fun a => a + 1⟩

end KernelReduceTest

end

/-! ### A private definition (outside the `public section`) -/

namespace KernelReduceTest

@[kernel_reduce] def secret (a : Nat) : Nat := a + 3

example : secret.raw 4 = 7 := Eq.refl 7

end KernelReduceTest
