module

public import KernelReduce
public import KernelReduceTest.Imports.Lib

/-!
`@[kernel_reduce!]`: the twins of the functions a twin calls, generated with it. The declarations
and the warnings are here; `KernelReduceTest.Imports.Use` evaluates the twins from another module.
`KernelReduceTest.Imports.A` and `KernelReduceTest.Imports.B` reach the same functions.
-/

@[expose] public section

namespace KernelReduceTest.Reach

open KernelReduceTest.Imports.Lib

/-! ### The kernel's `Nat` functions stay -/

@[kernel_reduce!] def gcdLcm (a b : Nat) : Nat := Nat.gcd a b + Nat.lcm a b

/--
info: @[expose] def KernelReduceTest.Reach.gcdLcm.raw : Nat → Nat → Nat :=
fun a b => (a.gcd b).add (Nat.lcm.raw a b)
-/
#guard_msgs in
#print gcdLcm.raw

-- called by name, not through `+` or `^`: without the stop list `!` would give them loops
@[kernel_reduce!] def natives (a b : Nat) : Nat := Nat.add a b + Nat.pow a b

/--
info: @[expose] def KernelReduceTest.Reach.natives.raw : Nat → Nat → Nat :=
fun a b => (a.add b).add (a.pow b)
-/
#guard_msgs in
#print natives.raw

-- `Nat.fold` is not reached either: its twin is not faster (`measuredNoGain`)
@[kernel_reduce!] def viaFold (n : Nat) : Nat := Nat.fold n (fun i _ acc => acc + i) 0

/--
info: @[expose] def KernelReduceTest.Reach.viaFold.raw : Nat → Nat :=
fun n => n.fold (fun i x acc => acc.add i) 0
-/
#guard_msgs in
#print viaFold.raw

/-! ### Chains: a wrapper, then the recursive function it calls -/

-- in core: `List.isSuffixOf` reverses both lists and calls `List.isPrefixOf`, which is recursive
@[kernel_reduce!] def ends3 (l : List Nat) : Bool := [3].isSuffixOf l

/--
info: @[expose] def KernelReduce.Reach.KernelReduceTest.Reach.List.isSuffixOf.raw.{u} : {α : Type u} →
  [BEq α] → List α → List α → Bool :=
fun {α} [BEq α] l₁ l₂ =>
  KernelReduce.Reach.KernelReduceTest.Reach.List.isPrefixOf.raw (List.reverse.raw l₁) (List.reverse.raw l₂)
-/
#guard_msgs in
#print KernelReduce.Reach.KernelReduceTest.Reach.List.isSuffixOf.raw

-- in another module of the project: `sumSqPlus` calls `sumSq`
@[kernel_reduce!] def viaSumSq (l : List Nat) : Nat := sumSqPlus l 1

/--
info: @[expose] def KernelReduce.Reach.KernelReduceTest.Reach.KernelReduceTest.Imports.Lib.sumSqPlus.raw :
List Nat →
  Nat → Nat :=
fun l k => (KernelReduce.Reach.KernelReduceTest.Reach.KernelReduceTest.Imports.Lib.sumSq.raw l).add k
-/
#guard_msgs in
#print KernelReduce.Reach.KernelReduceTest.Reach.KernelReduceTest.Imports.Lib.sumSqPlus.raw

-- well-founded recursion over a `Nat` measure: fuel
#guard_msgs in
@[kernel_reduce!] def viaHalvings (n : Nat) : Nat := halvings n + 1

/-! ### A function of this module gets the conventional names -/

def localErase (l : List Nat) : Nat := (l.erase 0).length + l.length

@[kernel_reduce!] def viaLocal (l : List Nat) : Nat := localErase l * 2

/--
info: @[expose] def KernelReduceTest.Reach.localErase.raw : List Nat → Nat :=
fun l =>
  (List.length.raw
        (List.rec (motive := fun x => Nat → List Nat) (fun x => [])
          (fun head tail tail_ih x => Bool.rec (head :: tail_ih x) tail (head.beq x)) l 0)).add
    (List.length.raw l)
-/
#guard_msgs in
#print localErase.raw

/-! ### A twin reached once is used by every later declaration -/

@[kernel_reduce!] def erase1 (l : List Nat) : Nat := (l.erase 0).length + 1

-- (at `Int`, where the twin of `List.erase` is called rather than unfolded)
@[kernel_reduce!] def erase2 (l : List Int) : Nat := (l.erase 0).length + 2

-- and by the plain attribute
@[kernel_reduce] def erase3 (l : List Int) : Nat := (l.erase 0).length + 3

/--
info: @[expose] def KernelReduceTest.Reach.erase3.raw : List Int → Nat :=
fun l => (List.length.raw (KernelReduce.Reach.KernelReduceTest.Reach.List.erase.raw l 0)).add 3
-/
#guard_msgs in
#print erase3.raw

-- a well-founded definition with `!`: its twin is generated, rolled back and generated again
#guard_msgs in
@[kernel_reduce!] def halvErase (l : List Nat) (n : Nat) : Nat :=
  if n ≤ 1 then (l.erase 0).length else halvErase l (n / 2) + 1
termination_by n
decreasing_by omega

/-! ### Functions that get no twin -/

-- `fib` uses the results two levels down: its twin is discarded, and the warning says why.
-- `fibPlus` gets a twin, which calls `fib`: the warning names `fib`
/--
warning: kernel_reduce: `KernelReduceTest.Reach.viaFibPlus.raw` calls, directly or through the twins
generated for it, functions that have no twin and that the kernel evaluates by their compiled recursion,
which is slow. `kernel_reduce!` could not generate their twins: `KernelReduceTest.Imports.Lib.fib` (no
direct recursion: the case `Nat.succ` uses more than the results for its immediate subterms).
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs in
@[kernel_reduce!] def viaFibPlus (n : Nat) : Nat := fibPlus n * 2

-- Later declarations that call `fibPlus` use its twin and are silent, with `!` or without, although
-- that twin calls `fib`: the warning was given where `fibPlus` was reached.
#guard_msgs in
@[kernel_reduce!] def viaFibPlus2 (n : Nat) : Nat := fibPlus n + 2

#guard_msgs in
@[kernel_reduce] def viaFibPlus3 (n : Nat) : Nat := fibPlus n + 3

-- mutual structural recursion
/--
warning: kernel_reduce: `KernelReduceTest.Reach.viaEven.raw` calls, directly or through the twins generated for it, functions that have no twin and that the kernel evaluates by their compiled recursion, which is slow. `kernel_reduce!` could not generate their twins: `KernelReduceTest.Imports.Lib.isOdd` (no direct recursion: it is defined by mutual recursion); `KernelReduceTest.Imports.Lib.isEven` (no direct recursion: it is defined by mutual recursion).
(`set_option kernel_reduce.leftovers false` turns this warning off)
---
trace: [kernel_reduce.reach] `KernelReduceTest.Imports.Lib.isOdd`: reaching
[kernel_reduce.reach] `KernelReduceTest.Imports.Lib.isOdd`: no twin (no direct recursion: it is defined by mutual recursion)
[kernel_reduce.reach] `KernelReduceTest.Imports.Lib.isEven`: reaching
[kernel_reduce.reach] `KernelReduceTest.Imports.Lib.isEven`: no twin (no direct recursion: it is defined by mutual recursion)
-/
#guard_msgs in
set_option trace.kernel_reduce.reach true in
@[kernel_reduce!] def viaEven (n : Nat) : Bool := isEven n && isOdd n

-- mutual well-founded recursion: `oddW` calls `evenW._mutual`, which gets fuel
/--
trace: [kernel_reduce.reach] `KernelReduceTest.Imports.Lib.oddW`: reaching
[kernel_reduce.reach] `KernelReduceTest.Imports.Lib.evenW._mutual`: reaching
[kernel_reduce.reach] `KernelReduceTest.Imports.Lib.evenW._mutual`: twin kept
[kernel_reduce.reach] `KernelReduceTest.Imports.Lib.oddW`: twin kept
[kernel_reduce.reach] `KernelReduceTest.Imports.Lib.evenW`: reaching
[kernel_reduce.reach] `KernelReduceTest.Imports.Lib.evenW`: twin kept
-/
#guard_msgs in
set_option trace.kernel_reduce.reach true in
@[kernel_reduce!] def viaEvenW (n : Nat) : Bool := evenW n && oddW n

/-! ### Theorems: only the Boolean checks reach -/

@[kernel_reduce!] theorem eraseLe (l : List Nat) (h : (l.erase 0).length ≤ 10) :
    (l.erase 0).length < 11 := by omega

/--
info: eraseLe.raw : ∀ (l : List Nat),
  (List.length.raw
            (List.rec (motive := fun x => Nat → List Nat) (fun x => [])
              (fun head tail tail_ih x => Bool.rec (head :: tail_ih x) tail (head.beq x)) l 0)).ble
        10 =
      true →
    (List.length.raw (KernelReduce.Reach.KernelReduceTest.Reach.List.erase.raw l 0)).lt 11
-/
#guard_msgs in
#check @eraseLe.raw

-- with `pack`: the packed check calls the reached twin of `sumSq`
#guard_msgs in
@[kernel_reduce! pack] theorem sqLe (l : List Nat) (h₁ : sumSq l ≤ 100) (h₂ : l.length ≤ 5) :
    sumSq l < 101 := by have := h₂; omega

-- a kept hypothesis does not reach, nor does the conclusion
@[kernel_reduce! keep h] theorem zerosKept (l : List Nat) (m : Nat) (h : countZeros l = m)
    (h' : m ≤ 3) : countZeros l ≤ 3 := by omega

/--
info: zerosKept.raw : ∀ (l : List Nat) (m : Nat), countZeros l = m → m.ble 3 = true → (countZeros l).le 3
-/
#guard_msgs in
#check @zerosKept.raw

/-! ### On a library function -/

-- `List.isSuffixOf` has a reached twin; tagged explicitly it gets the conventional names
attribute [kernel_reduce!] List.isSuffixOf

/--
info: @[expose] def List.isSuffixOf.raw.{u} : {α : Type u} → [BEq α] → List α → List α → Bool :=
fun {α} [BEq α] l₁ l₂ =>
  KernelReduce.Reach.KernelReduceTest.Reach.List.isPrefixOf.raw (List.reverse.raw l₁) (List.reverse.raw l₂)
-/
#guard_msgs in
#print List.isSuffixOf.raw

-- on a function of another module: it gets the conventional names, its callees reached ones
#guard_msgs in
attribute [kernel_reduce!] KernelReduceTest.Imports.Lib.lenSq

-- a private declaration reaches first; the twin is public all the same
#guard_msgs in
@[kernel_reduce!] private def privLk (l : List (Nat × Nat)) : Nat := (l.lookup 3).getD 0

@[kernel_reduce!] def pubLk (l : List (Nat × Nat)) : Nat := (l.lookup 3).getD 0 + 1

-- the twin of `List.lookup`, reached from `privLk`, is public: `pubLk.raw` unfolds it, and
-- another module evaluates `pubLk.raw`
/--
info: @[expose] def KernelReduce.Reach.KernelReduceTest.Reach.List.lookup.raw.{u, v} : {α : Type u} →
  {β : Type v} → [BEq α] → α → List (α × β) → Option β :=
fun {α} {β} [BEq α] x x_1 =>
  List.rec (motive := fun x => α → Option β) (fun x => none)
    (fun head tail tail_ih x => Bool.rec (tail_ih x) (some head.snd) (x == head.fst)) x_1 x
-/
#guard_msgs in
#print KernelReduce.Reach.KernelReduceTest.Reach.List.lookup.raw

end KernelReduceTest.Reach

end
