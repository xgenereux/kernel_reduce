module

public import KernelReduce

/-!
`@[kernel_reduce]` on structural recursion over inductive types other than `Nat`, and on matches.
The definitions come first (a bare `#guard_msgs` on one says it gets a direct recursion without a
warning); then each twin's `raw_eq` and `raw_def`, one pinned term per shape, and the evaluation
of every twin in the kernel (`Eq.refl`, no `decide`). `KernelReduceTest.Imports.Use` evaluates a
few of them from another module.
-/

@[expose] public section

namespace KernelReduceTest

universe u

/-! ### Types -/

/-- list-like -/
inductive Wit : Type
  | nil
  | cons (neg : Bool) (k c : Nat) (tl : Wit)

/-- a second list-like type, walked in lockstep with `Wit` -/
inductive Tab : Type
  | nil
  | cons (cA sA : Nat) (tl : Tab)

/-- two recursive constructors of different arity -/
inductive Pts : Type
  | nil
  | pt (i : Nat) (neg : Bool) (tl : Pts)
  | bound (u : Nat) (tl : Pts)

/-- two recursive fields, and a parameter -/
inductive Tree (α : Type u) : Type u
  | leaf
  | node (l : Tree α) (x : α) (r : Tree α)

/-! ### Direct recursion -/

-- a list-like type, the result used directly
#guard_msgs in
@[kernel_reduce] def witSum : Wit → Nat
  | .nil => 0
  | .cons neg k c tl => (if neg then k else k + c) + witSum tl

/-- an accumulator before the argument of the recursion and one after it -/
@[kernel_reduce] def witCount (n : Nat) : Nat → Wit → Nat → Bool
  | a, .nil, b => a + b == n
  | a, .cons _ k _ tl, b => witCount n (a + k) tl (b + 1)

/-- one step, taking the rest of the loop as a function, with arguments after it -/
@[kernel_reduce] def ptStep (i : Nat) (neg : Bool) (cont : Nat → Bool → Nat → Bool) (u : Nat)
    (pneg : Bool) (k : Nat) : Bool :=
  i == k + 1 && i ≤ u && (if pneg then !neg else neg) && cont u neg i

@[kernel_reduce] def ptsFinal (n k : Nat) : Bool := k == n

/-- two recursive constructors; the recursive call is passed as a continuation -/
@[kernel_reduce] def ptsLoop (n : Nat) : Pts → Nat → Bool → Nat → Bool
  | .nil, _, _, k => ptsFinal n k
  | .pt i neg tl, u, pneg, k => ptStep i neg (ptsLoop n tl) u pneg k
  | .bound v tl, _, pneg, k => ptsLoop n tl v pneg k

-- two recursive fields
#guard_msgs in
@[kernel_reduce] def Tree.sum : Tree Nat → Nat
  | .leaf => 0
  | .node l x r => l.sum + x + r.sum

/-- a parametrised type, a universe parameter, both results passed on -/
@[kernel_reduce] def Tree.fold {α : Type u} (f : α → Nat) : Tree α → Nat → Nat
  | .leaf, a => a
  | .node l x r, a => r.fold f (l.fold f (a + f x))

-- `List α`
#guard_msgs in
@[kernel_reduce] def foldSum {α : Type u} (f : α → Nat) : List α → Nat → Nat
  | [], a => a
  | x :: xs, a => foldSum f xs (a + f x)

-- the field itself used next to the result for it
#guard_msgs in
@[kernel_reduce] def lenPlus : List Nat → Nat
  | [] => 0
  | x :: xs => x + xs.length + lenPlus xs

/-- one step of `lockstep` -/
@[kernel_reduce] def lockStep (neg : Bool) (k c cA : Nat) (cont : Nat → Nat → Nat → Bool)
    (a XP XN : Nat) : Bool :=
  k ≤ c && (if neg then cont (a + 1) XP (XN + cA * c) else cont (a + 1) (XP + cA * c) XN)

@[kernel_reduce] def lockFinal (n sA a XP XN : Nat) : Bool := a == n && XN ≤ XP + sA

/-- a match on a second type inside the step (a matcher with two discriminants, which keeps the
tuple of earlier results as an argument until it is converted), and the recursive call passed as
a continuation with three arguments after it -/
@[kernel_reduce] def lockstep (n : Nat) : Wit → Tab → Nat → Nat → Nat → Nat → Bool
  | .nil, _, sA, a, XP, XN => lockFinal n sA a XP XN
  | .cons .., .nil, _, _, _, _ => false
  | .cons neg k c ws, .cons cA sA tab, _, a, XP, XN =>
    lockStep neg k c cA (lockstep n ws tab sA) a XP XN

-- recursion on `Nat` with a match on another type in the step
#guard_msgs in
@[kernel_reduce] def takeSum : Nat → List Nat → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, x :: xs => x + takeSum n xs

/-- a nested pattern, the recursion on the immediate subterm `b :: l` (the tuple of the results
below it is a variable whose type depends on the tail; no case uses it) -/
@[kernel_reduce] def pairSum : List Nat → Nat
  | [] => 0
  | [a] => a
  | a :: b :: l => a * b + pairSum (b :: l)

-- the same on `Nat`
#guard_msgs in
@[kernel_reduce] def stairs : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * stairs (n + 1) + n

-- a nested pattern on one of two recursive fields
#guard_msgs in
@[kernel_reduce] def Tree.spine : Tree Nat → Nat
  | .leaf => 0
  | .node .leaf x r => x + r.spine
  | .node (.node a y b) x r => (Tree.node a y b).spine + x + r.spine

-- a recursion in a `where` clause gets its twin with the function that calls it
#guard_msgs in
@[kernel_reduce] def total (l : List Nat) : Nat := go l 0
where go : List Nat → Nat → Nat
  | [], a => a
  | x :: xs, a => go xs (a + x)

/-- a `let`, and the result used under a binder and in one branch of an `if` -/
@[kernel_reduce] def withLet (f : Nat → Nat) : List Nat → Nat → Nat
  | [], a => a
  | x :: xs, a =>
    let y := f x + a
    if y ≤ 10 then withLet f xs y else (List.map (fun z => withLet f xs z) [y]).length

/-- a result type that depends on the argument -/
@[kernel_reduce] def depHead : (l : List Nat) → (if l.isEmpty then Bool else Nat)
  | [] => true
  | a :: _ => (a : Nat)

/-! ### Matches that are not recursions -/

/-- a default alternative (compiled to a sparse case analysis) -/
@[kernel_reduce] def ptsOk (n : Nat) : Pts → Bool
  | .pt _ neg tl => !neg && ptsLoop n tl 5 neg 0
  | _ => false

/-- a match on a term that is not a variable, on `Bool`, `Option` and `Nat`, and nested -/
@[kernel_reduce] def mixed (b : Bool) (o : Option Nat) (n : Nat) (l : List Nat) : Nat :=
  match b, o with
  | true, some k => (match n with | 0 => k | m + 1 => m + k)
  | false, some k => (match l.reverse with | [] => 0 | a :: _ => a + k)
  | _, none => 7

/-- literal patterns -/
@[kernel_reduce] def lits (n a : Nat) : Nat :=
  match n with
  | 0 => a
  | 1 => a + 1
  | k + 2 => k * a

/-- `casesOn` written out -/
@[kernel_reduce] def viaCasesOn (l : List Nat) : Nat := List.casesOn l 0 (fun a _ => a + 1)

/-- the structure `p` is taken apart by projections, not by a recursor -/
@[kernel_reduce] def swapAdd (p : Nat × Nat) (t : Tree Nat) : Nat :=
  match p, t with
  | (a, b), .leaf => a + 2 * b
  | (a, _), .node _ x _ => a + x

/-! ### Out of scope: the twin of the compiled term, and a warning -/

/--
warning: kernel_reduce: no direct recursion for `KernelReduceTest.fib` (the case `Nat.succ` uses more than the
results for its immediate subterms); `KernelReduceTest.fib.raw` is the twin of the compiled `brecOn` term,
which carries the results for all subterms and is slow in the kernel
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs (whitespace := lax) in
@[kernel_reduce] def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- reflexive -/
inductive Sup : Type
  | leaf (n : Nat)
  | sup (f : Nat → Sup)

/--
warning: kernel_reduce: no direct recursion for `KernelReduceTest.Sup.first` (`KernelReduceTest.Sup` has a
constructor with a field of function type into `KernelReduceTest.Sup`); `KernelReduceTest.Sup.first.raw` is
the twin of the compiled `brecOn` term, which carries the results for all subterms and is slow in the kernel
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs (whitespace := lax) in
@[kernel_reduce] def Sup.first : Sup → Nat
  | .leaf n => n
  | .sup f => (f 0).first

/-- an indexed family -/
inductive Vec (α : Type) : Nat → Type
  | nil : Vec α 0
  | cons {n : Nat} (a : α) (v : Vec α n) : Vec α (n + 1)

/--
warning: kernel_reduce: no direct recursion for `KernelReduceTest.Vec.sum` (`KernelReduceTest.Vec` is an
indexed family); `KernelReduceTest.Vec.sum.raw` is the twin of the compiled `brecOn` term, which carries the
results for all subterms and is slow in the kernel
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs (whitespace := lax) in
@[kernel_reduce] def Vec.sum : {n : Nat} → Vec Nat n → Nat
  | _, .nil => 0
  | _, .cons a v => a + v.sum

mutual
/-- mutual -/
inductive Even : Type
  | zero
  | succ (o : Odd)
/-- mutual -/
inductive Odd : Type
  | succ (e : Even)
end

/--
warning: kernel_reduce: no direct recursion for `KernelReduceTest.Even.size` (`KernelReduceTest.Even` is a
mutual inductive type); `KernelReduceTest.Even.size.raw` is the twin of the compiled `brecOn` term, which
carries the results for all subterms and is slow in the kernel
(`set_option kernel_reduce.leftovers false` turns this warning off)
---
warning: kernel_reduce: no direct recursion for `KernelReduceTest.Odd.size` (`KernelReduceTest.Odd` is a
mutual inductive type); `KernelReduceTest.Odd.size.raw` is the twin of the compiled `brecOn` term, which
carries the results for all subterms and is slow in the kernel
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs (whitespace := lax) in
mutual
@[kernel_reduce] def Even.size : Even → Nat
  | .zero => 0
  | .succ o => o.size + 1
@[kernel_reduce] def Odd.size : Odd → Nat
  | .succ e => e.size + 1
end

/-- nested -/
inductive Rose : Type
  | node (n : Nat) (cs : List Rose)

/--
warning: kernel_reduce: no direct recursion for `KernelReduceTest.Rose.sum` (`KernelReduceTest.Rose` is a
nested inductive type); `KernelReduceTest.Rose.sum.raw` is the twin of the compiled `brecOn` term, which
carries the results for all subterms and is slow in the kernel
(`set_option kernel_reduce.leftovers false` turns this warning off)
---
warning: kernel_reduce: no direct recursion for `KernelReduceTest.Rose.sums` (`KernelReduceTest.Rose` is a
nested inductive type); `KernelReduceTest.Rose.sums.raw` is the twin of the compiled `brecOn` term, which
carries the results for all subterms and is slow in the kernel
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs (whitespace := lax) in
mutual
@[kernel_reduce] def Rose.sum : Rose → Nat
  | .node n cs => n + Rose.sums cs
@[kernel_reduce] def Rose.sums : List Rose → Nat
  | [] => 0
  | r :: rs => r.sum + Rose.sums rs
end

/--
warning: kernel_reduce: no fuel recursion for `KernelReduceTest.ack` (its termination measure is not a `Nat`);
`KernelReduceTest.ack.raw` is the twin of the compiled `WellFounded.fix` term, which the kernel may not be
able to evaluate
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs (whitespace := lax) in
@[kernel_reduce] def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

-- well-founded recursion over a `Nat` measure of one argument that is not a `Nat`: fuel recursion;
-- the test `l = []` on a list stays a `decide`, which the leftover report points out
/--
warning: kernel_reduce: `KernelReduceTest.lenWF.raw` keeps terms that the kernel evaluates by unfolding
instances, matchers or `Decidable` values, which is slow:
  decide (x = [])
(`set_option kernel_reduce.leftovers false` turns this warning off)
-/
#guard_msgs (whitespace := lax) in
@[kernel_reduce] def lenWF (l : List Nat) : Nat := if _h : l = [] then 0 else 1 + lenWF l.tail
termination_by l.length
decreasing_by cases l <;> simp_all


/-- every twin comes with `f.raw_eq : ∀ xs, f.raw xs = f xs` and `f.raw_def : f.raw = f` -/
macro "#twin " f:ident : command =>
  `(example := @$(Lean.mkIdent (f.getId ++ `raw_eq))
    example : @$(Lean.mkIdent (f.getId ++ `raw)) = @$f := @$(Lean.mkIdent (f.getId ++ `raw_def)))

#twin witSum
#twin witCount
#twin ptStep
#twin ptsLoop
#twin Tree.sum
#twin Tree.fold
#twin foldSum
#twin lenPlus
#twin lockstep
#twin takeSum
#twin pairSum
#twin stairs
#twin Tree.spine
#twin total
#twin total.go
#twin withLet
#twin depHead
#twin lits
#twin ptsOk
#twin mixed
#twin viaCasesOn
#twin swapAdd
-- the out-of-scope definitions have them too (for the twin of the compiled term)
#twin fib
#twin Sup.first
#twin Vec.sum
#twin Even.size
#twin Rose.sum
#twin ack
#twin lenWF

/-! ### Shapes -/

-- arguments before and after the argument of the recursion stay outside the recursor
/--
info: @[expose] def KernelReduceTest.witCount.raw : Nat → Nat → Wit → Nat → Bool :=
fun n x x_1 x_2 =>
  Wit.rec (motive := fun x => Nat → Nat → Bool) (fun x x_3 => (x.add x_3).beq n)
    (fun neg k c tl tl_ih x x_3 => tl_ih (x.add k) (x_3.add 1)) x_1 x x_2
-/
#guard_msgs in
#print witCount.raw

-- the cases are single applications; the one for `pt` is η-reduced over all three arguments
-- after the continuation, the one for `bound` keeps the binder of the bound it replaces
/--
info: @[expose] def KernelReduceTest.ptsLoop.raw : Nat → Pts → Nat → Bool → Nat → Bool :=
fun n x x_1 x_2 x_3 =>
  Pts.rec (motive := fun x => Nat → Bool → Nat → Bool) (fun x x_4 => ptsFinal.raw n)
    (fun i neg tl tl_ih => ptStep.raw i neg tl_ih) (fun u tl tl_ih x => tl_ih u) x x_1 x_2 x_3
-/
#guard_msgs in
#print ptsLoop.raw

/--
info: @[expose] def KernelReduceTest.Tree.fold.raw.{u} : {α : Type u} → (α → Nat) → Tree α → Nat → Nat :=
fun {α} f x x_1 =>
  Tree.rec (motive := fun x => Nat → Nat) (fun x => x) (fun l x r l_ih r_ih x_2 => r_ih (l_ih (x_2.add (f x)))) x x_1
-/
#guard_msgs in
#print Tree.fold.raw

-- the match on the table is a `Tab.rec` under the binder of the table, with the remaining four
-- arguments in its motive; the step is `lockStep.raw` applied to variables and to the result
/--
info: @[expose] def KernelReduceTest.lockstep.raw : Nat → Wit → Tab → Nat → Nat → Nat → Nat → Bool :=
fun n x x_1 x_2 x_3 x_4 x_5 =>
  Wit.rec (motive := fun x => Tab → Nat → Nat → Nat → Nat → Bool) (fun x => lockFinal.raw n)
    (fun neg k c tl tl_ih x =>
      Tab.rec (motive := fun x => Nat → Nat → Nat → Nat → Bool) (fun x x_6 x_7 x_8 => false)
        (fun cA sA tl tl_ih_1 x => lockStep.raw neg k c cA (tl_ih tl sA)) x)
    x x_1 x_2 x_3 x_4 x_5
-/
#guard_msgs in
#print lockstep.raw

-- no matcher, no proof of the default alternative
/--
info: @[expose] def KernelReduceTest.ptsOk.raw : Nat → Pts → Bool :=
fun n x =>
  Pts.rec false (fun i neg tl tl_ih => Bool.rec false (ptsLoop.raw n tl 5 neg 0) (Bool.rec true false neg))
    (fun u tl tl_ih => false) x
-/
#guard_msgs in
#print ptsOk.raw

/--
info: @[expose] def KernelReduceTest.mixed.raw : Bool → Option Nat → Nat → List Nat → Nat :=
fun b o n l =>
  Bool.rec
    (Option.rec 7
      (List.rec (motive := fun x => Nat → Nat) (fun val => 0) (fun head tail tail_ih b => head.add b)
        (List.reverse.raw l))
      o)
    (Option.rec 7 (Nat.rec (motive := fun n => Nat → Nat) (fun val => val) (fun n n_ih b => n.add b) n) o) b
-/
#guard_msgs in
#print mixed.raw

/--
info: @[expose] def KernelReduceTest.viaCasesOn.raw : List Nat → Nat :=
fun l => List.rec 0 (fun head tail tail_ih => head.add 1) l
-/
#guard_msgs in
#print viaCasesOn.raw

/--
info: @[expose] def KernelReduceTest.swapAdd.raw : Nat × Nat → Tree Nat → Nat :=
fun p t => Tree.rec (p.fst.add (Nat.mul 2 p.snd)) (fun l x r l_ih r_ih => p.fst.add x) t
-/
#guard_msgs in
#print swapAdd.raw

-- well-founded recursion on a list's length: fuel
/--
info: @[expose] def KernelReduceTest.lenWF.raw : List Nat → Nat :=
fun x =>
  Nat.rec (motive := fun _ => List Nat → Nat) lenWF (fun _ g x => Bool.rec (Nat.add 1 (g x.tail)) 0 (decide (x = [])))
    (List.length.raw x).succ x
-/
#guard_msgs in
#print lenWF.raw

-- nested patterns: nested recursors, and no tuple of earlier results
/--
info: @[expose] def KernelReduceTest.pairSum.raw : List Nat → Nat :=
fun x =>
  List.rec 0 (fun head tail tail_ih => List.rec head (fun head_1 tail tail_ih_1 => (head.mul head_1).add tail_ih) tail)
    x
-/
#guard_msgs in
#print pairSum.raw

/--
info: @[expose] def KernelReduceTest.withLet.raw : (Nat → Nat) → List Nat → Nat → Nat :=
fun f x x_1 =>
  List.rec (motive := fun x => Nat → Nat) (fun x => x)
    (fun head tail tail_ih x =>
      have y := (f head).add x;
      Bool.rec (List.length.raw (List.map.raw (fun z => tail_ih z) [y])) (tail_ih y) (y.ble 10))
    x x_1
-/
#guard_msgs in
#print withLet.raw

/--
info: @[expose] def KernelReduceTest.lits.raw : Nat → Nat → Nat :=
fun n a =>
  Nat.rec a (fun n => Nat.rec (motive := fun n => Nat → Nat) (fun n_ih => a.add 1) (fun n n_ih n_ih_1 => n.mul a) n) n
-/
#guard_msgs in
#print lits.raw

/-! ### Evaluation in the kernel -/

def wit3 : Wit := .cons true 1 10 (.cons false 2 20 (.cons true 3 30 .nil))
def tab3 : Tab := .cons 2 5 (.cons 3 6 (.cons 4 7 (.cons 9 9 .nil)))
def pts4 : Pts := .pt 0 false (.pt 1 true (.bound 9 (.pt 2 false (.pt 3 true .nil))))
def tree5 : Tree Nat := .node (.node .leaf 1 .leaf) 2 (.node (.node .leaf 3 .leaf) 4 .leaf)

example : witSum.raw wit3 = 26 := Eq.refl 26
example : witCount.raw 9 0 wit3 0 = true := Eq.refl true
example : witCount.raw 8 0 wit3 0 = false := Eq.refl false
example : ptsLoop.raw 3 (.pt 1 true (.bound 9 (.pt 2 false (.pt 3 true .nil)))) 5 false 0 = true :=
  Eq.refl true
-- the second point is beyond the bound in force (`2 ≤ 1` fails)
example : ptsLoop.raw 3 (.pt 1 true (.bound 1 (.pt 2 false (.pt 3 true .nil)))) 5 false 0 = false :=
  Eq.refl false
example : Tree.sum.raw tree5 = 10 := Eq.refl 10
example : Tree.fold.raw (fun x : Nat => x * x) tree5 1 = 31 := Eq.refl 31
example : Tree.fold.raw String.length (.node .leaf "ab" (.node .leaf "cde" .leaf)) 0 = 5 :=
  Eq.refl 5
example : foldSum.raw (fun x : Nat => 2 * x) [1, 2, 3] 0 = 12 := Eq.refl 12
example : lenPlus.raw [5, 6, 7] = 21 := Eq.refl 21
-- XN = 2·10 + 4·30 = 140, XP = 3·20 = 60 more than at the start, the last total is 7
example : lockstep.raw 3 wit3 tab3 0 0 73 0 = true := Eq.refl true
example : lockstep.raw 3 wit3 tab3 0 0 72 0 = false := Eq.refl false
example : lockstep.raw 4 wit3 tab3 0 0 73 0 = false := Eq.refl false
-- the table is too short
example : lockstep.raw 3 wit3 (.cons 2 5 .nil) 0 0 0 0 = false := Eq.refl false
example : takeSum.raw 2 [5, 6, 7] = 11 := Eq.refl 11
example : ptsOk.raw 3 pts4 = true := Eq.refl true
example : ptsOk.raw 3 (.bound 1 pts4) = false := Eq.refl false
example : ptsOk.raw 3 .nil = false := Eq.refl false
example : mixed.raw true (some 3) 5 [] = 7 := Eq.refl 7
example : mixed.raw false (some 3) 0 [1, 2, 5] = 8 := Eq.refl 8
example : mixed.raw false none 0 [] = 7 := Eq.refl 7
example : viaCasesOn.raw [4, 1] = 5 := Eq.refl 5
example : swapAdd.raw (1, 2) .leaf = 5 := Eq.refl 5
example : swapAdd.raw (1, 2) tree5 = 3 := Eq.refl 3
example : lenWF.raw [1, 2, 3] = 3 := Eq.refl 3
example : pairSum.raw [1, 2, 3, 4] = 24 := Eq.refl 24
example : stairs.raw 5 = 27 := Eq.refl 27
example : Tree.spine.raw tree5 = 10 := Eq.refl 10
example : total.raw [1, 2, 3] = 6 := Eq.refl 6
example : withLet.raw (fun x => x + 1) [1, 2, 3] 0 = 9 := Eq.refl 9
example : withLet.raw (fun x => x + 9) [1, 2, 3] 0 = 1 := Eq.refl 1
example : depHead.raw [] = true := Eq.refl true
example : depHead.raw [4, 5] = (4 : Nat) := Eq.refl (4 : Nat)
example : lits.raw 0 3 = 3 := Eq.refl 3
example : lits.raw 1 3 = 4 := Eq.refl 4
example : lits.raw 7 3 = 15 := Eq.refl 15
-- the twins of the compiled terms are correct, and on these the kernel evaluates them
example : fib.raw 10 = 55 := Eq.refl 55
example : Sup.first.raw (.sup fun n => .leaf (n + 4)) = 4 := Eq.refl 4
example : Vec.sum.raw (.cons 1 (.cons 2 .nil)) = 3 := Eq.refl 3
example : Even.size.raw (.succ (.succ .zero)) = 2 := Eq.refl 2
example : Rose.sum.raw (.node 1 [.node 2 [], .node 3 [.node 4 []]]) = 10 := Eq.refl 10

-- `propext` from `Simp`, `Quot.sound` from `funext`
/-- info: 'KernelReduceTest.lockstep.raw_def' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lockstep.raw_def

-- `kernel_reduce.leftovers` turns off the warning on a recursion that stays compiled too
#guard_msgs in
set_option kernel_reduce.leftovers false in
@[kernel_reduce] def fibQuiet : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fibQuiet n + fibQuiet (n + 1)

#guard_msgs in
set_option kernel_reduce.leftovers false in
@[kernel_reduce] def ackQuiet : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ackQuiet m 1
  | m + 1, n + 1 => ackQuiet m (ackQuiet (m + 1) n)
termination_by m n => (m, n)

end KernelReduceTest
