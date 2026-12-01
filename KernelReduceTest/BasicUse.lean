module

public import KernelReduceTest.Basic

/-!
The twins of `KernelReduceTest.Basic`, seen from another module: the `#guard_msgs` checks pin the
generated terms and statements, the `example`s and theorems evaluate them in the kernel.
-/

public section
open KernelReduceTest

/--
info: @[expose] def KernelReduceTest.absSubLe.raw : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
fun XP XN Xd YP YN Yd δn δd =>
  Bool.rec false
    ((((YP.mul Xd).add (XN.mul Yd)).mul δd).ble ((δn.mul (Xd.mul Yd)).add (((YN.mul Xd).add (XP.mul Yd)).mul δd)))
    ((((XP.mul Yd).add (YN.mul Xd)).mul δd).ble ((δn.mul (Xd.mul Yd)).add (((XN.mul Yd).add (YP.mul Xd)).mul δd)))
-/
#guard_msgs in
#print absSubLe.raw
example : ∀ XP XN Xd YP YN Yd δn δd : Nat,
    absSubLe.raw XP XN Xd YP YN Yd δn δd = absSubLe XP XN Xd YP YN Yd δn δd :=
  absSubLe.raw_eq
/--
info: @[expose] def KernelReduceTest.fact.raw : Nat → Nat :=
fun x => Nat.rec 1 (fun n n_ih => (n.add 1).mul n_ih) x
-/
#guard_msgs in
#print fact.raw
/-- info: toy.raw : ∀ (a b : Nat) (z : Int), (a.mul 2).ble (b.add 1) = true → z = ↑a → z * 2 ≤ ↑(b.add 1) -/
#guard_msgs in
#check @toy.raw
example : absSubLe.raw 1 2 3 4 5 6 7 8 = true := Eq.refl true
theorem t1 : (5:Int) * 2 ≤ (10 + 1 : Nat) := toy.raw 5 10 5 (Eq.refl true) rfl
-- `a ≤ b ∧ b ≤ a` is one check
example := toy2.raw 3 3 (fun _ => 2) (Eq.refl true) rfl
/--
info: @[expose] def KernelReduceTest.toy3.ok : Nat → Nat → Nat → Bool :=
fun a b c =>
  ((a.sub b).add
        ((b.sub c).add
          ((c.sub b).add
            (Bool.rec (nat_lit 1) (nat_lit 0)
              (absSubLe.raw a (nat_lit 0) (nat_lit 1) c (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1)))))).beq
    (nat_lit 0)
-/
#guard_msgs in
set_option pp.natLit true in
#print toy3.ok
theorem t3 : (3 : Int) ≤ (3 : Nat) := toy3.raw 3 3 3 3 rfl (Eq.refl true)

/-! ### `keep`

The `#guard_msgs` checks are on the printed statement, so they see the spelling; the `example`s and
theorems after them check that the statement accepts the proofs a caller would pass. -/

theorem pow_5_3 : Nat.pow 5 3 = 125 := Eq.refl 125

-- `hP` stays an equation, in raw spelling and in place; `hN` is a Boolean check
/--
info: powLe.raw : ∀ (N m P : Nat), N.pow m = P → Nat.ble (nat_lit 1) N = true → Nat.le (nat_lit 1) P
-/
#guard_msgs (whitespace := lax) in
set_option pp.natLit true in
#check @powLe.raw
-- an equation proof for `hP`, `Eq.refl true` for `hN`
theorem t4 : Nat.le 1 125 := powLe.raw 5 3 125 pow_5_3 (Eq.refl true)
/-- info: 't4' does not depend on any axioms -/
#guard_msgs in
#print axioms t4

-- two kept hypotheses, one of them mentioning `fact`, which they state with `fact.raw`
theorem fact_6 : fact.raw (Nat.mul 2 3) = 720 := Eq.refl 720
theorem t5 : Nat.mul 720 7 = Nat.mul (fact.raw (Nat.mul 2 3)) (Nat.add (Nat.mul 2 3) 1) :=
  keep2.raw 3 720 7 fact_6 (Eq.refl true) (Eq.refl 7)

-- `pack keep`: the kept hypothesis keeps its position; the packed check sits where the last
-- Boolean one was and has no term for `hν`
/--
info: packKeep.raw : ∀ (f : Nat → Nat) (a b c ν : Nat),
  f (a.add (nat_lit 1)) = ν → packKeep.ok a b c ν = true → a.le (f (a.add (nat_lit 1)))
-/
#guard_msgs (whitespace := lax) in
set_option pp.natLit true in
#check @packKeep.raw
example : packKeep.ok = fun a b c ν =>
    Nat.beq (Nat.add (Nat.sub a b) (Nat.add (Nat.sub b c) (Nat.add (Nat.sub c b) (Nat.sub c ν))))
      0 :=
  rfl
theorem t6 (f : Nat → Nat) (hf : f (Nat.add 2 1) = 7) : Nat.le 2 (f (Nat.add 2 1)) :=
  packKeep.raw f 2 5 5 7 hf (Eq.refl true)

-- a redundant `keep` (the hypothesis is not decidable) changes nothing; `h` is still a check
example := keepNoop.raw 2 2 (fun _ => 2) rfl (Eq.refl true)

/-! ### More statements -/

-- `upack.ok` takes `α`, `f`, `x`, and is universe polymorphic
/--
info: @[expose] def KernelReduceTest.upack.ok.{u} : (α : Type u) → (α → Nat) → α → Bool :=
fun α f x => (((f x).sub (nat_lit 3)).add (Nat.sub (nat_lit 1) (f x))).beq (nat_lit 0)
-/
#guard_msgs in
set_option pp.natLit true in
#print upack.ok
theorem t7 : Nat.le (Nat.mul (Nat.add 1 1) (Nat.add 1 1)) 9 :=
  upack.raw (fun n : Nat => n + 1) 1 (Eq.refl true)

/--
info: @[expose] def KernelReduceTest.pred.raw : Nat → Nat → Prop :=
fun a b => (a.add (nat_lit 1)).le b ∧ b.le (Nat.mul (nat_lit 2) a)
-/
#guard_msgs in
set_option pp.natLit true in
#print pred.raw

example : Nat.add 1 (Nat.mul 2 2) = Nat.add (Nat.mul 2 2) 1 := noHyp.raw 1 2

example : Nat.le 3 (Nat.add 4 1) := packOne.raw 3 4 (Eq.refl true)
-- one check: no `packOne.ok`
/-- error: Unknown constant `KernelReduceTest.packOne.ok` -/
#guard_msgs in
#check packOne.ok

/-! ### Handwritten twins -/

/--
info: @[expose] def KernelReduceTest.useSlow.raw : Nat → Nat :=
fun a => (slow.raw a).add (nat_lit 1)
-/
#guard_msgs in
set_option pp.natLit true in
#print useSlow.raw
example : useSlow.raw 5 = 11 := Eq.refl 11

/-! ### Other kinds of definition -/

example : dbl.raw 5 = 11 := Eq.refl 11

/--
info: @[expose] def KernelReduceTest.bumpNat.raw : Bump Nat :=
{ bump := fun a => a.add (nat_lit 1) }
-/
#guard_msgs in
set_option pp.natLit true in
#print bumpNat.raw

end
