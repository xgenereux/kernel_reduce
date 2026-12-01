module

public import KernelReduce

/-!
`@[kernel_reduce]` on `min`/`max`, divisibility and bounded quantifiers, and the warning about
leftovers (terms a twin keeps that the kernel evaluates by unfolding). The declarations and the
warnings they give come first; then one pinned term or statement per mechanism, and the
evaluation of every twin in the kernel.
-/

@[expose] public section

namespace KernelReduceTest.Fragment

/-! ### `min`, `max`, `≥`, `>`

`min a b` unfolds to `if Nat.le a b then a else b`: the comparison is seen after its instance is
unfolded. -/

@[kernel_reduce] def minOf (a b : Nat) : Nat := min a b

@[kernel_reduce] def maxOf (a b : Nat) : Nat := max a b

@[kernel_reduce] def spread (a b : Nat) : Bool := min a b < max a b

@[kernel_reduce] def geGt (a b : Nat) : Bool := a ≥ b && a > b

/-- `min`/`max` in hypotheses -/
@[kernel_reduce] theorem minMax (a b c : Nat) (h₁ : min a b ≤ c) (h₂ : c < max a b) :
    min a b < max a b := Nat.lt_of_le_of_lt h₁ h₂

/-! ### Divisibility -/

@[kernel_reduce] def dvd (a b : Nat) : Bool := a ∣ b

/-- a class whose `Nat` instance tests `∣` and `<`: unfolding the instance unfolds them too
(`∃ c, b = Nat.mul a c`, `Nat.lt a b`) before `Simp` sees them -/
class Divides (α : Type) where
  divides : α → α → Bool

instance : Divides Nat := ⟨fun a b => a ∣ b && a < b⟩

@[kernel_reduce] def properDvd (a b : Nat) : Bool := Divides.divides a b

/-! ### Bounded quantifiers -/

@[kernel_reduce] def ball (n : Nat) (f : Nat → Nat) : Bool := decide (∀ i, i < n → f i ≤ 10)

@[kernel_reduce] def bex (n : Nat) (f : Nat → Nat) : Bool := decide (∃ i, i < n ∧ f i ≤ 10)

@[kernel_reduce] def ballLe (n : Nat) (f : Nat → Nat) : Bool := decide (∀ i ≤ n, f i ≤ 10)

@[kernel_reduce] def bexLe (n : Nat) (f : Nat → Nat) : Bool := decide (∃ i ≤ n, f i ≤ 10)

/-- a body that mentions another variable -/
@[kernel_reduce] def allMem (l : List Nat) (k : Nat) : Bool := decide (∀ x ∈ l, x + k ≤ 10)

@[kernel_reduce] def exMem (l : List Nat) (k : Nat) : Bool := decide (∃ x ∈ l, x * k = 10)

-- nested, the inner bound the outer variable
#guard_msgs in
@[kernel_reduce] def nested (n m : Nat) : Bool := decide (∀ i < n, ∀ j < i, i * j ≠ m)

-- inside `&&` and `if`
#guard_msgs in
@[kernel_reduce] def inside (n m : Nat) : Bool :=
  (m ≤ 3 && decide (∀ i < n, i ≤ m)) || (if ∃ i < n, i = m then true else false)

/-- literal bounds: the recursor is not unrolled, and `Nat.succ 5` is the literal `6` -/
@[kernel_reduce] def literal (f : Nat → Nat) : Bool :=
  decide (∀ i : Nat, i < 5 → f i ≤ 10) && decide (∀ i : Nat, i ≤ 5 → f i ≤ 10)

/-- a bounded hypothesis is a Boolean check -/
@[kernel_reduce] theorem bounded (n : Nat) (f : Nat → Nat) (h : ∀ i < n, f i ≤ 10) (k : Nat)
    (hk : k < n) : f k ≤ 10 := h k hk

/-- with `keep` it stays a proposition -/
@[kernel_reduce keep h] theorem boundedKeep (n : Nat) (f : Nat → Nat) (h : ∀ i < n, f i ≤ 10)
    (k : Nat) (hk : k < n) : f k ≤ 10 := h k hk

/-- divisibility and a quantifier over a list, as hypotheses -/
@[kernel_reduce] theorem dvdHyp (a b : Nat) (h : a ∣ b) (_h₂ : ∃ x ∈ [1, 2, 3], x = a) :
    a ∣ b * 2 := Nat.dvd_mul_right_of_dvd h 2

/-! ### Leftovers -/

/--
warning: kernel_reduce: `KernelReduceTest.Fragment.intCmp.raw` keeps terms that the kernel evaluates by
unfolding instances, matchers or `Decidable` values, which is slow:
  decide (a * b ≤ a + 3)
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs (whitespace := lax) in
@[kernel_reduce] def intCmp (a b : Int) : Bool := a * b ≤ a + 3

-- four leftovers, of which three are shown; the `decide` inside the `match` is part of it and
-- is not listed apart from it
/--
warning: kernel_reduce: `KernelReduceTest.Fragment.four.raw` keeps terms that the kernel evaluates by
unfolding instances, matchers or `Decidable` values, which is slow:
  decide (a ≤ b)
  decide (x = [])
  match s with
  | "a" => Bool.rec 3 1 (decide (a = b))
  | x => 2
… and 1 more
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs (whitespace := lax) in
@[kernel_reduce] def four (s : String) (a b : Int) (x : List Nat) : Nat :=
  (if a ≤ b then 1 else 2) + (if x = [] then 1 else 2) +
    (match s with | "a" => if a = b then 1 else 3 | _ => 2) + (if s = "" then 1 else 2)

-- a Boolean check that keeps a match on a string
/--
warning: kernel_reduce: `KernelReduceTest.Fragment.strCheck.raw` keeps terms that the kernel evaluates by
unfolding instances, matchers or `Decidable` values, which is slow:
  match s with
  | "a" => 1
  | x => 2
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs (whitespace := lax) in
@[kernel_reduce] theorem strCheck (s : String) (n : Nat)
    (h : (match s with | "a" => 1 | _ => 2) ≤ n) : 1 ≤ n := by
  split at h <;> omega

-- with `pack` the checks are the body of `strPack.ok`, and that is the name shown
/--
warning: kernel_reduce: `KernelReduceTest.Fragment.strPack.ok` keeps terms that the kernel evaluates by
unfolding instances, matchers or `Decidable` values, which is slow:
  match s with
  | "a" => 1
  | x => 2
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs (whitespace := lax) in
@[kernel_reduce pack] theorem strPack (s : String) (n : Nat)
    (h : (match s with | "a" => 1 | _ => 2) ≤ n) (h' : n ≤ 5) : 1 ≤ n := by
  have := h'
  split at h <;> omega

-- an `Int` hypothesis does not land in the fragment: it stays a proposition, and no warning
#guard_msgs in
@[kernel_reduce] theorem intHyp (n : Nat) (z : Int) (hz : z * z ≤ 9) (hn : n ≤ 3) :
    z * z ≤ 9 ∧ n ≤ 3 := ⟨hz, hn⟩

-- the option turns the warning off
#guard_msgs in
set_option kernel_reduce.leftovers false in
@[kernel_reduce] def intQuiet (a b : Int) : Bool := a * b ≤ a + 3

/-! ### Equality of Booleans -/

@[kernel_reduce] def sameBool (a b : Bool) : Bool := a == b

@[kernel_reduce] def isOff (b : Bool) : Bool := b == false

#guard_msgs in
@[kernel_reduce] def pickBool (a b : Bool) (n : Nat) : Nat := if a = b then n else 0

-- `^^` is `!=` (so `!=` is tested here); its second operand, however large, occurs once in the twin
@[kernel_reduce] def xorOf (a b : Bool) (n : Nat) : Bool := !(a ^^ b && decide (n % 2 = 1))

-- a hypothesis `b = false` or `a = b` between Booleans is a Boolean check; `b = true` is one
-- already
@[kernel_reduce] theorem boolHyps (p : Nat → Bool) (a b : Bool) (x : Nat) (h₁ : p x = false)
    (h₂ : a = b) (h₃ : b = true) (hx : x ≤ 3) : p x = false ∧ a = b ∧ b = true ∧ x ≤ 3 :=
  ⟨h₁, h₂, h₃, hx⟩

#guard_msgs in
@[kernel_reduce keep h₂] theorem boolKeep (a b : Bool) (x : Nat) (h₂ : a = b) (hx : x ≤ 3) :
    a = b ∧ x ≤ 3 := ⟨h₂, hx⟩


/-! ### `min`, `max`, `≥`, `>` -/

/--
info: @[expose] def KernelReduceTest.Fragment.minOf.raw : Nat → Nat → Nat :=
fun a b => Bool.rec b a (a.ble b)
-/
#guard_msgs in
#print minOf.raw
example : minOf.raw 3 5 = 3 := Eq.refl 3
example : minOf.raw 5 3 = 3 := Eq.refl 3

example : maxOf.raw 3 5 = 5 := Eq.refl 5
example : maxOf.raw 5 3 = 5 := Eq.refl 5

example : spread.raw 3 5 = true := Eq.refl true
example : spread.raw 4 4 = false := Eq.refl false

/--
info: @[expose] def KernelReduceTest.Fragment.geGt.raw : Nat → Nat → Bool :=
fun a b => Bool.rec false (b.succ.ble a) (b.ble a)
-/
#guard_msgs in
#print geGt.raw
example : geGt.raw 5 3 = true := Eq.refl true
example : geGt.raw 3 3 = false := Eq.refl false

/--
info: minMax.raw : ∀ (a b c : Nat),
  (Bool.rec b a (a.ble b)).ble c = true →
    c.succ.ble (Bool.rec a b (a.ble b)) = true → (if a.le b then a else b).lt (if a.le b then b else a)
-/
#guard_msgs in
set_option pp.natLit true in
#check @minMax.raw
example : min 2 7 < max 2 7 := minMax.raw 2 7 4 (Eq.refl true) (Eq.refl true)

/-! ### Divisibility -/

/--
info: @[expose] def KernelReduceTest.Fragment.dvd.raw : Nat → Nat → Bool :=
fun a b => (b.mod a).beq (nat_lit 0)
-/
#guard_msgs in
set_option pp.natLit true in
#print dvd.raw
example : dvd.raw 3 12 = true := Eq.refl true
example : dvd.raw 5 12 = false := Eq.refl false
-- `0 ∣ b` exactly when `b = 0`
example : dvd.raw 0 0 = true := Eq.refl true
example : dvd.raw 0 7 = false := Eq.refl false

-- the `∣` and `<` of the instance, unfolded before `Simp` sees them
/--
info: @[expose] def KernelReduceTest.Fragment.properDvd.raw : Nat → Nat → Bool :=
fun a b => Bool.rec false (a.succ.ble b) ((b.mod a).beq (nat_lit 0))
-/
#guard_msgs in
set_option pp.natLit true in
#print properDvd.raw
example : properDvd.raw 3 12 = true := Eq.refl true
example : properDvd.raw 12 12 = false := Eq.refl false

/-! ### Bounded quantifiers -/

/--
info: @[expose] def KernelReduceTest.Fragment.ball.raw : Nat → (Nat → Nat) → Bool :=
fun n f => Nat.rec true (fun i ih => KernelReduce.allStep ((f i).ble (nat_lit 10)) ih) n
-/
#guard_msgs in
set_option pp.natLit true in
#print ball.raw
example : ball.raw 0 (fun _ => 100) = true := Eq.refl true
example : ball.raw 6 (fun i => 2 * i) = true := Eq.refl true
example : ball.raw 7 (fun i => 2 * i) = false := Eq.refl false
-- a long loop: `Eq.refl true` goes through the elaborator's `isDefEq` first, which stops at about
-- 300 steps (`maxRecDepth`); `decide +kernel` leaves the check to the kernel
example : ball.raw 200 (fun i => i % 7) = true := Eq.refl true
theorem ball_long : ball.raw 10000 (fun i => i % 7) = true := by decide +kernel
/-- info: 'KernelReduceTest.Fragment.ball_long' does not depend on any axioms -/
#guard_msgs in
#print axioms ball_long

example : bex.raw 0 (fun _ => 0) = false := Eq.refl false
example : bex.raw 5 (fun i => 20 - i) = false := Eq.refl false
example : bex.raw 11 (fun i => 20 - i) = true := Eq.refl true

example : ballLe.raw 0 (fun i => 11 - i) = false := Eq.refl false
example : ballLe.raw 5 (fun i => 2 * i) = true := Eq.refl true
example : ballLe.raw 6 (fun i => 2 * i) = false := Eq.refl false

/--
info: @[expose] def KernelReduceTest.Fragment.bexLe.raw : Nat → (Nat → Nat) → Bool :=
fun n f => Nat.rec false (fun i ih => KernelReduce.anyStep ((f i).ble (nat_lit 10)) ih) n.succ
-/
#guard_msgs in
set_option pp.natLit true in
#print bexLe.raw
example : bexLe.raw 0 (fun i => 10 - i) = true := Eq.refl true
example : bexLe.raw 9 (fun i => 20 - i) = false := Eq.refl false
example : bexLe.raw 10 (fun i => 20 - i) = true := Eq.refl true

/--
info: @[expose] def KernelReduceTest.Fragment.allMem.raw : List Nat → Nat → Bool :=
fun l k => List.rec true (fun x x_1 ih => KernelReduce.allStep ((x.add k).ble (nat_lit 10)) ih) l
-/
#guard_msgs in
set_option pp.natLit true in
#print allMem.raw
example : allMem.raw [] 100 = true := Eq.refl true
example : allMem.raw [1, 5, 7] 3 = true := Eq.refl true
example : allMem.raw [1, 5, 8] 3 = false := Eq.refl false

example : exMem.raw [] 1 = false := Eq.refl false
example : exMem.raw [1, 5, 7] 2 = true := Eq.refl true
example : exMem.raw [1, 4, 7] 2 = false := Eq.refl false

example : nested.raw 5 7 = true := Eq.refl true
example : nested.raw 5 6 = false := Eq.refl false

example : inside.raw 5 2 = true := Eq.refl true
example : inside.raw 5 9 = false := Eq.refl false
example : inside.raw 10 9 = true := Eq.refl true

/--
info: @[expose] def KernelReduceTest.Fragment.literal.raw : (Nat → Nat) → Bool :=
fun f =>
  Bool.rec false (Nat.rec true (fun i ih => KernelReduce.allStep ((f i).ble (nat_lit 10)) ih) (nat_lit 6))
    (Nat.rec true (fun i ih => KernelReduce.allStep ((f i).ble (nat_lit 10)) ih) (nat_lit 5))
-/
#guard_msgs in
set_option pp.natLit true in
#print literal.raw
example : literal.raw (fun i => 2 * i) = true := Eq.refl true
example : literal.raw (fun i => 3 * i) = false := Eq.refl false

-- the bounded hypothesis is a Boolean check, proved by `Eq.refl true`
/--
info: bounded.raw : ∀ (n : Nat) (f : Nat → Nat),
  Nat.rec true (fun i ih => KernelReduce.allStep ((f i).ble (nat_lit 10)) ih) n = true →
    ∀ (k : Nat), k.succ.ble n = true → (f k).le (nat_lit 10)
-/
#guard_msgs in
set_option pp.natLit true in
#check @bounded.raw
example : Nat.le (Nat.mul 2 3) 10 :=
  bounded.raw 5 (fun i => 2 * i) (Eq.refl true) 3 (Eq.refl true)
-- with `keep h` it stays a proposition, which the original hypothesis proves
example (h : ∀ i < 5, 2 * i ≤ 10) : Nat.le (Nat.mul 2 3) 10 :=
  boundedKeep.raw 5 (fun i => 2 * i) h 3 (Eq.refl true)
-- `∣` and `∃ x ∈ [1, 2, 3]` are checks
example : 3 ∣ 12 * 2 := dvdHyp.raw 3 12 (Eq.refl true) (Eq.refl true)

/-! ### Leftovers: the twins are still correct -/

example : intCmp.raw 1 3 = true := Eq.refl true
example : four.raw "a" 1 1 [] = 5 := Eq.refl 5
example : Nat.le 1 4 := strCheck.raw "a" 4 (Eq.refl true)
-- the `Int` hypothesis stays a proposition, the other is a check
example : 2 * 2 ≤ (9 : Int) ∧ Nat.le 3 3 := intHyp.raw 3 2 (by decide) (Eq.refl true)

/-! ### Equality of Booleans -/

/--
info: @[expose] def KernelReduceTest.Fragment.sameBool.raw : Bool → Bool → Bool :=
fun a b => Bool.rec (motive := fun x => Bool → Bool) (fun x => Bool.rec true false x) (fun x => x) a b
-/
#guard_msgs in
set_option pp.natLit true in
#print sameBool.raw

/--
info: @[expose] def KernelReduceTest.Fragment.isOff.raw : Bool → Bool :=
fun b => Bool.rec true false b
-/
#guard_msgs in
set_option pp.natLit true in
#print isOff.raw



/--
info: boolHyps.raw : ∀ (p : Nat → Bool) (a b : Bool) (x : Nat),
  Bool.rec true false (p x) = true →
    Bool.rec (motive := fun x => Bool → Bool) (fun x => Bool.rec true false x) (fun x => x) a b = true →
      b = true → x.ble (nat_lit 3) = true → p x = false ∧ a = b ∧ b = true ∧ x.le (nat_lit 3)
-/
#guard_msgs in
set_option pp.natLit true in
#check @boolHyps.raw

/--
info: @[expose] def KernelReduceTest.Fragment.xorOf.raw : Bool → Bool → Nat → Bool :=
fun a b n =>
  Bool.rec true false
    (Bool.rec (motive := fun x => Bool → Bool) (fun x => x) (fun x => Bool.rec true false x) a
      (Bool.rec false ((n.mod (nat_lit 2)).beq (nat_lit 1)) b))
-/
#guard_msgs in
set_option pp.natLit true in
#print xorOf.raw

example : xorOf.raw true true 3 = true := Eq.refl true
example : xorOf.raw true false 3 = false := Eq.refl false


example : sameBool.raw false false = true := Eq.refl true
example : isOff.raw false = true := Eq.refl true
example : pickBool.raw true true 7 = 7 := Eq.refl 7
example := boolHyps.raw (fun n => Nat.ble 5 n) true true 2 (Eq.refl true) (Eq.refl true)
  (Eq.refl true) (Eq.refl true)
example := boolKeep.raw true true 2 rfl (Eq.refl true)

end KernelReduceTest.Fragment

end
