module

public import KernelReduce

/-!
Call-site specialisation: inside a definition body or a Boolean check, a twin with class arguments
that is called at `Nat`/`Bool` instances is unfolded in place, and its class operations are
converted. Elsewhere, and in conclusions, the generic twin is called.
-/

@[expose] public section

namespace KernelReduceTest.Specialise

/-! ### Listed core functions, at `Nat`

`List.sum`, `List.count`, `List.contains`, `List.max?` and `List.min?` have twins in the list of
`KernelReduce.Core`: the plain attribute specialises them. `sumHasMax` in `KernelReduceTest.Core`
pins the shape for `sum`, `contains` and `max?`; the other two are evaluated here. -/

@[kernel_reduce] def cnt (l : List Nat) : Nat := l.count 3

@[kernel_reduce] def mn (l : List Nat) : Nat := l.min?.getD 0

/-! ### Core functions reached by `!`, at `Nat`

`List.lookup` and `List.eraseDups` are not in the list: `!` generates their twins, which are
specialised in the same way. -/

@[kernel_reduce!] def lk (l : List (Nat × Nat)) : Nat := (l.lookup 3).getD 0

/--
info: @[expose] def KernelReduceTest.Specialise.lk.raw : List (Nat × Nat) → Nat :=
fun l =>
  Option.getD.raw
    (List.rec (motive := fun x => Nat → Option Nat) (fun x => none)
      (fun head tail tail_ih x => Bool.rec (tail_ih x) (some head.snd) (x.beq head.fst)) l 3)
    0
-/
#guard_msgs in
#print lk.raw

#guard_msgs in
@[kernel_reduce!] def dd (l : List Nat) : Nat := l.eraseDups.length

example : cnt.raw [3, 1, 3] = 2 := Eq.refl _
example : mn.raw [3, 9, 2] = 2 := Eq.refl _
example : lk.raw [(1, 5), (3, 7), (3, 8)] = 7 := Eq.refl _
example : dd.raw [1, 2, 1, 3, 2] = 3 := Eq.refl _

/-! ### A partial application -/

@[kernel_reduce] def sums (xss : List (List Nat)) : List Nat := xss.map List.sum

/--
info: @[expose] def KernelReduceTest.Specialise.sums.raw : List (List Nat) → List Nat :=
fun xss => List.map.raw (List.foldr.raw (fun x1 x2 => x1.add x2) 0) xss
-/
#guard_msgs in
#print sums.raw

example : sums.raw [[1, 2], [], [3]] = [3, 0, 3] := Eq.refl _

/-! ### Not at a carrier: the generic twin is called

`sumHasMaxInt` in `KernelReduceTest.Core` pins the shape at `Int`. -/

@[kernel_reduce] def pairHas (l : List (Nat × Nat)) : Bool := l.contains (1, 2)

example : pairHas.raw [(0, 0), (1, 2)] = true := Eq.refl _

-- a reached twin at a non-carrier: called, not unfolded
@[kernel_reduce!] def intLk (l : List (Int × Nat)) : Nat := (l.lookup (-3)).getD 0

example : intLk.raw [(1, 5), (-3, 7)] = 7 := Eq.refl _

/-! ### The plain attribute, after an explicit tag on a generic function -/

/-- generic over the arithmetic -/
def sumSq {α : Type} [Add α] [Mul α] [Zero α] : List α → α
  | [] => 0
  | x :: xs => x * x + sumSq xs

#guard_msgs in
attribute [kernel_reduce] sumSq

@[kernel_reduce] def sumSqNat (l : List Nat) : Nat := sumSq l + 1

example : sumSqNat.raw [1, 2, 3] = 15 := Eq.refl _

/-! ### A fuel twin is not unfolded

The class arguments are arguments of the fuel recursion (its motive is the type of `halvSum`), so
its step binds them again and would stay generic: unfolding the twin at `Nat` would gain nothing.
The call stays a call. -/

/-- well-founded recursion over a `Nat` measure, generic over the arithmetic -/
def halvSum {α : Type} [Add α] [Zero α] (f : Nat → α) (n : Nat) : α :=
  if n ≤ 1 then 0 else f n + halvSum f (n / 2)
termination_by n
decreasing_by omega

#guard_msgs in
attribute [kernel_reduce] halvSum

@[kernel_reduce] def halvSumNat (n : Nat) : Nat := halvSum (fun i => i) n

/--
info: @[expose] def KernelReduceTest.Specialise.halvSumNat.raw : Nat → Nat :=
fun n => halvSum.raw (fun i => i) n
-/
#guard_msgs in
#print halvSumNat.raw

example : halvSumNat.raw 16 = 30 := Eq.refl _

/-! ### `Bool` as the carrier: `==` is `decide (a = b)`, converted by cases -/

@[kernel_reduce] def hasTrue (l : List Bool) : Bool := l.contains true

/--
info: @[expose] def KernelReduceTest.Specialise.hasTrue.raw : List Bool → Bool :=
fun l =>
  List.rec false
    (fun head =>
      Bool.rec (motive := fun x => List Bool → Bool → Bool) (fun tail tail_ih => tail_ih) (fun tail tail_ih => true)
        head)
    l
-/
#guard_msgs in
#print hasTrue.raw

example : hasTrue.raw [false, true] = true := Eq.refl _

@[kernel_reduce] def countOf (b : Bool) (l : List Bool) : Nat := l.count b

example : countOf.raw false [false, true, false] = 2 := Eq.refl _

/-! ### A class operation the conversion does not reach: the warning shows it -/

class Weight (α : Type) where
  weight : α → Nat

/-- a `match` on a numeral stays a matcher -/
instance : Weight Nat where
  weight n := match n with
    | 5 => 1
    | _ => 0

def totalWeight {α : Type} [Weight α] : List α → Nat
  | [] => 0
  | x :: l => Weight.weight x + totalWeight l

/--
warning: kernel_reduce: `KernelReduceTest.Specialise.weightOf.raw` keeps terms that the kernel evaluates by unfolding instances, matchers or `Decidable` values, which is slow:
  match head with
  | 5 => 1
  | x => 0
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs (whitespace := lax) in
@[kernel_reduce!] def weightOf (l : List Nat) : Nat := totalWeight l

example : weightOf.raw [5, 1, 5] = 2 := Eq.refl _

/-! ### A hypothesis stays a Boolean check when unfolding brings in a `decide`

The instance compares integers, which the conversion leaves as a `decide`. Unfolded, the check
would keep it and the hypothesis would stay a proposition; so the check calls the twin instead,
as it would without the unfolding. -/

class Small (α : Type) where
  small : α → Bool

instance : Small Nat where
  small n := (n : Int) ≤ 3

def countSmall {α : Type} [Small α] : List α → Nat
  | [] => 0
  | x :: l => (Small.small x).toNat + countSmall l

@[kernel_reduce!] theorem smallLe (l : List Nat) (h : countSmall l ≤ 2) : countSmall l < 3 := by
  omega

/--
info: smallLe.raw : ∀ (l : List Nat), (countSmall.raw l).ble 2 = true → (countSmall.raw l).lt 3
-/
#guard_msgs in
#check @smallLe.raw

example := smallLe.raw [1, 7, 2] (Eq.refl true)

/-! ### Theorems: the Boolean checks are specialised, the conclusion is not -/

@[kernel_reduce] theorem sumLe (l : List Nat) (h : l.sum ≤ 10) : l.sum < 11 := by omega

/--
info: sumLe.raw : ∀ (l : List Nat), (List.foldr.raw (fun x1 x2 => x1.add x2) 0 l).ble 10 = true → (List.sum.raw l).lt 11
-/
#guard_msgs in
#check @sumLe.raw

example : List.sum.raw [1, 2, 3] < 11 :=
  sumLe.raw [1, 2, 3] (Eq.refl true)

@[kernel_reduce pack] theorem cntLe (l : List Nat) (h₁ : l.count 3 ≤ 2) (h₂ : l.sum ≤ 100) :
    l.count 3 < 3 := by have := h₂; omega

example : List.count.raw 3 [3, 1] < 3 :=
  cntLe.raw [3, 1] (Eq.refl true)

end KernelReduceTest.Specialise

end
