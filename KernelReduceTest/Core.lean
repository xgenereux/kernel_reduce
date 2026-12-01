module

public import KernelReduce

/-!
The twins of core functions that `KernelReduce.Core` ships, used from tagged definitions; the
redirection of a function that also occurs in a type; structural recursion over a type whose
parameter is an instance of itself; and the hint for a recursive function without a twin. Then a
few generated terms pinned, the twin of every function of the list evaluated in the kernel
(`Eq.refl`), and the tagged definitions evaluated.
-/

@[expose] public section

namespace KernelReduceTest.Core

/-! ### Tagged definitions that call listed functions -/

/-- several listed functions in one definition: its twin calls their twins -/
@[kernel_reduce] def stats (l : List Nat) (k : Nat) : Nat :=
  l.foldl (· + ·) 0 + (l.filter (· ≤ k)).length + (l.map (· * 2)).reverse.headD 0 +
    (if l.all (· ≤ 100) then 1 else 0)

/-- a check over two lists walked together -/
@[kernel_reduce] def pairsOk (xs ys : List Nat) : Bool :=
  (xs.zip ys).all fun p => p.1 ≤ p.2

/-- `Option`, `Nat` and `Bool` functions -/
@[kernel_reduce] def misc (o : Option Nat) (n : Nat) (b : Bool) : Nat :=
  o.getD 0 + (o.map (· + 1)).getD 0 + n.sqrt + b.toNat + Nat.repeat (· + 2) n 0

/-! ### Listed generic functions

`List.sum`, `List.contains`, `List.max?` have twins generic over `[Add α]`, `[BEq α]`, `[Max α]`:
called at `Nat` they are unfolded in place and converted, at `Int` the generic twin is called. -/

@[kernel_reduce] def sumHasMax (l : List Nat) : Nat :=
  l.sum + (if l.contains 3 then 1 else 0) + l.max?.getD 0

@[kernel_reduce] def sumHasMaxInt (l : List Int) : Int :=
  l.sum + (if l.contains 3 then 1 else 0) + l.max?.getD 0

/-! ### A function that also occurs in a type

`List.length` occurs in the type of the instance argument of `l[i]?`, which mentions
`i < l.length`: replacing it there would not be type correct. It is replaced where it is called,
and left in that type. -/

@[kernel_reduce] def third (l : List Nat) : Nat := l[2]?.getD 0 + l.length

/-- the same in the statement of a theorem, in a Boolean check and in a hypothesis that stays a
proposition -/
@[kernel_reduce] theorem getLe (l : List Nat) (i : Nat) (h : l[i]?.getD 0 + l.length ≤ 10)
    (_h' : l[i]? = some (l.length - 1)) : l[i]?.getD 0 + l.length ≤ 10 + 0 * l.length := by
  omega

/-! ### Recursion over a type whose parameter is the type itself -/

/-- a tree with a parameter -/
inductive Tree (α : Type) : Type
  | leaf
  | node (l : Tree α) (x : α) (r : Tree α)

@[kernel_reduce] def Tree.size {α : Type} : Tree α → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

/-- `x : Tree Nat` is a field of `Tree (Tree Nat)` but not a recursive one -/
@[kernel_reduce] def Tree.sizes : Tree (Tree Nat) → Nat
  | .leaf => 0
  | .node l x r => l.sizes + x.size + r.sizes

/-- the same with `List (List Nat)` -/
@[kernel_reduce] def lens : List (List Nat) → Nat
  | [] => 0
  | x :: xs => x.length + lens xs


/-! ### Tagging a listed function again changes nothing -/

#guard_msgs in
attribute [kernel_reduce] List.foldl

/-! ### A call to a recursive function without a twin -/

-- `List.foldl` has a twin: no warning
#guard_msgs in
@[kernel_reduce] def total (l : List Nat) : Nat := l.foldl (· + ·) 0

-- `List.isPrefixOf` is recursive and has no twin; with a leftover: one warning, two sentences
/--
warning: kernel_reduce: `KernelReduceTest.Core.mixedHint.raw` keeps terms that the kernel evaluates by
unfolding instances, matchers or `Decidable` values, which is slow:
  decide (x ≤ 3)
It also calls functions that have no twin and that the kernel evaluates by their compiled recursion,
which is slow: `List.isPrefixOf`. `@[kernel_reduce!]` on this declaration generates their twins; so does
`attribute [kernel_reduce] List.isPrefixOf` before it.
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs (whitespace := lax) in
@[kernel_reduce] def mixedHint (l : List Nat) (x : Int) : Bool := x ≤ 3 && [2].isPrefixOf l

-- more than five: the first five, and how many more
/--
warning: kernel_reduce: `KernelReduceTest.Core.many.raw` calls functions that have no twin and that the
kernel evaluates by their compiled recursion, which is slow: `List.lookup`, `List.erase`,
`List.isPrefixOf`, `List.eraseDups`, `List.removeAll` and 2 more. `@[kernel_reduce!]` on this
declaration generates their twins; so does `attribute [kernel_reduce] List.lookup List.erase
List.isPrefixOf List.eraseDups List.removeAll` before it.
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs (whitespace := lax) in
@[kernel_reduce] def many (l : List Nat) (ps : List (Nat × Nat)) : Nat :=
  (ps.lookup 2 |>.getD 0) + (l.erase 2).length + (if l.isPrefixOf [1] then 1 else 0) +
    l.eraseDups.length + (l.removeAll [3]).length + (l.insert 4).length +
    (if l.isSuffixOf [1] then 1 else 0)

-- in the Boolean check of a theorem
/--
warning: kernel_reduce: `KernelReduceTest.Core.eraseLe.raw` calls functions that have no twin and that
the kernel evaluates by their compiled recursion, which is slow: `List.erase`. `@[kernel_reduce!]` on
this declaration generates their twins; so does `attribute [kernel_reduce] List.erase` before it.
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs (whitespace := lax) in
@[kernel_reduce] theorem eraseLe (l : List Nat) (h : (l.erase 0).length ≤ 3) :
    (l.erase 0).length < 4 := by omega


-- `w` is not recursive and has no twin, but it calls `List.erase`: both are named (so is
-- `List.removeAll`, which is not recursive but runs core's `List.filter`; `many` names it)
def w (l : List Nat) : Nat := (l.erase 0).length

/--
warning: kernel_reduce: `KernelReduceTest.Core.viaW.raw` calls functions that have no twin and that the
kernel evaluates by their compiled recursion, which is slow: `KernelReduceTest.Core.w`, `List.erase`.
`@[kernel_reduce!]` on this declaration generates their twins; so does `attribute [kernel_reduce]
KernelReduceTest.Core.w List.erase` before it.
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs (whitespace := lax) in
@[kernel_reduce] def viaW (l : List Nat) : Nat := w l + (l.erase 0).length

/-- a type that mentions a number -/
def NatAt (_ : Nat) : Type := Nat

-- a listed function in the result type is left there; the call in the body is redirected
@[kernel_reduce] def lenType (l : List Nat) : NatAt l.length := (l.headD 0 + l.length : Nat)

-- `List.length` only in the result type, where it cannot be replaced: it is skipped, and
-- `List.headD` is still redirected
@[kernel_reduce] def lenOnlyType (l : List Nat) : NatAt l.length := (l.headD 0 : Nat)

-- `++` goes through `HAppend`, `List.append` is redirected
@[kernel_reduce] def appends (a b : List Nat) : Nat := (a ++ b).length + (List.append a b).length

-- tagged first, as the warning about `many` says: no warning
attribute [kernel_reduce] List.removeAll

#guard_msgs in
@[kernel_reduce] def viaRemoveAll' (l : List Nat) : Nat := (l.removeAll [0]).length + 1


/-! ### Shapes -/

/--
info: @[expose] def List.foldl.raw.{u, v} : {α : Type u} → {β : Type v} → (α → β → α) → α → List β → α :=
fun {α} {β} f x x_1 =>
  List.rec (motive := fun x => α → α) (fun x => x) (fun head tail tail_ih x => tail_ih (f x head)) x_1 x
-/
#guard_msgs in
set_option pp.natLit true in
#print List.foldl.raw

/--
info: @[expose] def List.flatten.raw.{u_1} : {α : Type u_1} → List (List α) → List α :=
fun {α} x => List.rec [] (fun head tail tail_ih => List.append.raw head tail_ih) x
-/
#guard_msgs in
set_option pp.natLit true in
#print List.flatten.raw

/--
info: @[expose] def Nat.sqrt.iter.raw : Nat → Nat → Nat :=
fun n x =>
  Nat.rec (motive := fun _ => Nat → Nat → Nat) Nat.sqrt.iter
    (fun _ g n x =>
      have next := (x.add (n.div x)).div (nat_lit 2);
      Bool.rec x (g n next) (next.succ.ble x))
    x.succ n x
-/
#guard_msgs in
set_option pp.natLit true in
#print Nat.sqrt.iter.raw

/--
info: @[expose] def KernelReduceTest.Core.stats.raw : List Nat → Nat → Nat :=
fun l k =>
  (((List.foldl.raw (fun x1 x2 => x1.add x2) (nat_lit 0) l).add
            (List.length.raw (List.filter.raw (fun x => x.ble k) l))).add
        (List.headD.raw (List.reverse.raw (List.map.raw (fun x => x.mul (nat_lit 2)) l)) (nat_lit 0))).add
    (Bool.rec (nat_lit 0) (nat_lit 1) (List.all.raw l fun x => x.ble (nat_lit 100)))
-/
#guard_msgs in
set_option pp.natLit true in
#print stats.raw

/--
info: @[expose] def KernelReduceTest.Core.third.raw : List Nat → Nat :=
fun l => (Option.getD.raw l[nat_lit 2]? (nat_lit 0)).add (List.length.raw l)
-/
#guard_msgs in
set_option pp.natLit true in
#print third.raw

/--
info: getLe.raw : ∀ (l : List Nat) (i : Nat),
  ((Option.getD.raw l[i]? (nat_lit 0)).add (List.length.raw l)).ble (nat_lit 10) = true →
    l[i]? = some ((List.length.raw l).sub (nat_lit 1)) →
      ((Option.getD.raw l[i]? (nat_lit 0)).add (List.length.raw l)).le
        (Nat.add (nat_lit 10) (Nat.mul (nat_lit 0) (List.length.raw l)))
-/
#guard_msgs in
set_option pp.natLit true in
#check @getLe.raw

/--
info: @[expose] def KernelReduceTest.Core.Tree.sizes.raw : Tree (Tree Nat) → Nat :=
fun x => Tree.rec (nat_lit 0) (fun l x r l_ih r_ih => (l_ih.add (Tree.size.raw x)).add r_ih) x
-/
#guard_msgs in
set_option pp.natLit true in
#print Tree.sizes.raw

-- `List.length` only in the result type, where it stays; `List.headD` is redirected
/--
info: @[expose] def KernelReduceTest.Core.lenOnlyType.raw : (l : List Nat) → NatAt l.length :=
fun l => List.headD.raw l (nat_lit 0)
-/
#guard_msgs in
set_option pp.natLit true in
#print lenOnlyType.raw

-- the listed generic twins, unfolded at `Nat`
/--
info: @[expose] def KernelReduceTest.Core.sumHasMax.raw : List Nat → Nat :=
fun l =>
  ((List.foldr.raw (fun x1 x2 => x1.add x2) (nat_lit 0) l).add
        (Bool.rec (nat_lit 0) (nat_lit 1)
          (List.rec false
            (fun head =>
              Bool.rec (motive := fun x => List Nat → Bool → Bool) (fun tail tail_ih => tail_ih)
                (fun tail tail_ih => true) (Nat.beq (nat_lit 3) head))
            l))).add
    (Option.getD.raw
      (List.rec none (fun head tail tail_ih => some (List.foldl.raw (fun x y => Bool.rec x y (x.ble y)) head tail)) l)
      (nat_lit 0))
-/
#guard_msgs in
set_option pp.natLit true in
#print sumHasMax.raw

-- and called at `Int`
/--
info: @[expose] def KernelReduceTest.Core.sumHasMaxInt.raw : List Int → Int :=
fun l => List.sum.raw l + Bool.rec 0 1 (List.contains.raw l 3) + Option.getD.raw (List.max?.raw l) 0
-/
#guard_msgs in
set_option pp.natLit true in
#print sumHasMaxInt.raw

/-! ### Every function of the list, evaluated by its twin -/

-- `List`
example : List.length.raw [1, 2, 3] = 3 := Eq.refl 3
example : List.foldl.raw (fun a b => a + b) 0 [1, 2, 3] = 6 := Eq.refl 6
example : List.foldr.raw (fun a b => a - b) 0 [5, 3, 1] = 3 := Eq.refl 3
example : List.all.raw [1, 2, 3] (fun x => Nat.ble x 3) = true := Eq.refl true
example : List.any.raw [1, 2, 3] (fun x => Nat.beq x 4) = false := Eq.refl false
example : List.map.raw (fun x => x + 1) [1, 2] = [2, 3] := Eq.refl _
example : List.filter.raw (fun x => Nat.ble x 2) [1, 2, 3] = [1, 2] := Eq.refl _
example : List.append.raw [1] [2, 3] = [1, 2, 3] := Eq.refl _
example : List.reverseAux.raw [1, 2] [3] = [2, 1, 3] := Eq.refl _
example : List.reverse.raw [1, 2, 3] = [3, 2, 1] := Eq.refl _
example : List.zipWith.raw (fun a b => a * b) [1, 2, 3] [4, 5] = [4, 10] := Eq.refl _
example : List.zip.raw [1, 2] [3, 4, 5] = [(1, 3), (2, 4)] := Eq.refl _
example : List.range.raw 4 = [0, 1, 2, 3] := Eq.refl _
example : List.replicate.raw 3 7 = [7, 7, 7] := Eq.refl _
example : List.take.raw 2 [1, 2, 3] = [1, 2] := Eq.refl _
example : List.drop.raw 2 [1, 2, 3] = [3] := Eq.refl _
example : List.headD.raw [4, 5] 0 = 4 := Eq.refl 4
example : List.getLast.raw [4, 5] (List.cons_ne_nil _ _) = 5 := Eq.refl 5
example : List.getLast?.raw [4, 5] = some 5 := Eq.refl _
example : List.getLastD.raw ([] : List Nat) 9 = 9 := Eq.refl 9
example : List.flatten.raw [[1], [], [2, 3]] = [1, 2, 3] := Eq.refl _
example : List.flatMap.raw (fun x => [x, x]) [1, 2] = [1, 1, 2, 2] := Eq.refl _
example : List.and.raw [true, false] = false := Eq.refl false
example : List.or.raw [false, true] = true := Eq.refl true
example : List.find?.raw (fun x => Nat.ble 2 x) [1, 2, 3] = some 2 := Eq.refl _
example : List.countP.raw (fun x => Nat.ble 2 x) [1, 2, 3] = 2 := Eq.refl 2
example : List.takeWhile.raw (fun x => Nat.ble x 2) [1, 2, 3, 1] = [1, 2] := Eq.refl _
example : List.dropWhile.raw (fun x => Nat.ble x 2) [1, 2, 3, 1] = [3, 1] := Eq.refl _
example : List.unzip.raw [(1, 2), (3, 4)] = ([1, 3], [2, 4]) := Eq.refl _
example : List.zipIdx.raw [7, 8] 1 = [(7, 1), (8, 2)] := Eq.refl _
example : List.filterMap.raw (fun x => if x = 2 then none else some x) [1, 2, 3] = [1, 3] :=
  Eq.refl _
example : List.partition.raw (fun x => Nat.ble x 2) [1, 3, 2] = ([1, 2], [3]) := Eq.refl _
example : List.span.raw (fun x => Nat.ble x 2) [1, 3, 2] = ([1], [3, 2]) := Eq.refl _
example : List.intersperse.raw 0 [1, 2, 3] = [1, 0, 2, 0, 3] := Eq.refl _
example : List.splitAt.raw 1 [1, 2, 3] = ([1], [2, 3]) := Eq.refl _
example : List.dropLast.raw [1, 2, 3] = [1, 2] := Eq.refl _
example : List.head?.raw [4, 5] = some 4 := Eq.refl _
example : List.isEmpty.raw [4, 5] = false := Eq.refl false
example : List.sum.raw [1, 2, 3] = 6 := Eq.refl 6
example : List.elem.raw 2 [1, 2, 3] = true := Eq.refl true
example : List.contains.raw [1, 2, 3] 4 = false := Eq.refl false
example : List.count.raw 3 [3, 1, 3] = 2 := Eq.refl 2
example : List.max?.raw [3, 9, 2] = some 9 := Eq.refl _
example : List.min?.raw [3, 9, 2] = some 2 := Eq.refl _
example : List.min?.raw ([] : List Nat) = none := Eq.refl _

-- `Nat`
example : Nat.pred.raw 10000000000000000000000 = 9999999999999999999999 := Eq.refl _
example : Nat.repeat.raw (fun a => a + 3) 4 1 = 13 := Eq.refl 13
example : Nat.sqrt.raw 1000000000000 = 1000000 := Eq.refl 1000000
example : Nat.testBit.raw 5 2 = true := Eq.refl true
example : Nat.lcm.raw 4000000000000000000000 6 = 12000000000000000000000 := Eq.refl _

-- `Option`, `Bool`, `Prod`
example : Option.map.raw (fun x => x + 1) (some 1) = some 2 := Eq.refl _
example : Option.bind.raw (some 1) (fun x => some (x + 1)) = some 2 := Eq.refl _
example : Option.elim.raw (none : Option Nat) 5 id = 5 := Eq.refl 5
example : Option.getD.raw (some 4) 0 = 4 := Eq.refl 4
example : Option.isSome.raw (some 4) = true := Eq.refl true
example : Option.isNone.raw (some 4) = false := Eq.refl false
example : Option.any.raw (fun x => Nat.ble x 5) (some 4) = true := Eq.refl true
example : Bool.toNat.raw true = 1 := Eq.refl 1
example : Prod.map.raw (fun x => x + 1) id (1, 2) = (2, 2) := Eq.refl _

/-! ### The tagged definitions -/

example : stats.raw [3, 1, 2] 2 = 13 := Eq.refl 13
example : pairsOk.raw [1, 2] [1, 3, 0] = true := Eq.refl true
example : misc.raw (some 3) 4 true = 18 := Eq.refl 18
example : third.raw [1, 2, 3, 4] = 7 := Eq.refl 7
example := getLe.raw [1, 2, 3] 1 (Eq.refl true) (by decide)
example : Tree.sizes.raw (.node .leaf (.node .leaf 1 .leaf) (.node .leaf .leaf .leaf)) = 1 :=
  Eq.refl 1
example : lens.raw [[1], [], [2, 3]] = 3 := Eq.refl 3
example : total.raw [1, 2, 3] = 6 := Eq.refl 6
example : lenType.raw [4, 5] = (6 : Nat) := Eq.refl (6 : Nat)
example : lenOnlyType.raw [4, 5] = (4 : Nat) := Eq.refl (4 : Nat)
example : appends.raw [1] [2, 3] = 6 := Eq.refl 6
example : viaW.raw [0, 1, 2] = 4 := Eq.refl 4
example : sumHasMax.raw [1, 3, 2] = 10 := Eq.refl 10
example : sumHasMaxInt.raw [1, -3, 2] = 2 := Eq.refl 2

end KernelReduceTest.Core

end
