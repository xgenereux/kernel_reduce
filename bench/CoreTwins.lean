import KernelReduce

/-!
# Kernel timings of the core twins

The measurements behind the list of `KernelReduce/Core.lean`. For each function the kernel alone
(`Environment.addDeclCore`) checks `lhs = value` by `Eq.refl`, with the core function in `lhs` and
with its twin substituted; minimum of 5 runs, in µs. A function is admitted when the twin is at
least 1.2 times faster ("ratio", or "net" for a function timed inside a loop).

The data are opaque definitions holding list literals: 2000 numbers below 1000 (`nums`), the same
in 200 lists of 10 (`chunks`), 2000 pairs (`pairs`), and 2000 numbers around 10³³ (`bigNums`, for
`Nat.pred` and `Nat.sqrt`). A list-valued result is forced by the same consumer on both sides. A
function that does not recurse is called four times per element in a `List.foldl.raw` loop
("x4"); "net" subtracts the empty loop ("baseline loop") from both sides, and errs towards 1. The
expected values come from compiled code on `numVals` and `bigNumVals`; a rejected statement, or a
row whose functions do not occur in it, throws.

The first table replaces each shipped function by its twin. Generic functions (`List.sum`,
`List.max?`, …) are unfolded at their call sites instead, so the second table times them through
tagged definitions at `Nat` (`sumAt nums` against `sumAt.raw nums`). The third tags locally the
candidates that were left out; `Nat.fold`, `Nat.foldRev`, `Nat.all` and `Nat.any` run to 500,
since one check at 2000 takes 2.5 to 4.7 s.

Run `lake env lean bench/CoreTwins.lean` after `lake build` (about a minute). To add a row, add
an entry to `shipped`, `shippedAtNat` or `leftOut` (`loop1`/`loop4` build the per-element loop).
The left-hand side must name the literals (`nums`, …), the value the compiled lists (`numVals`,
…): a left-hand side that names `numVals` still checks, but times `List.map … (List.range 2000)`.
-/

open Lean Meta Elab Term

-- elaborating and timing a table is one `#eval`, far over the default heartbeat limit
set_option maxHeartbeats 0

/-! ### Data -/

def numVals : List Nat := (List.range 2000).map (· * 7919 % 1000)
def bigNumVals : List Nat := (List.range 2000).map fun i => (i * 7919 % 1000 + 1) * 10 ^ 30 + i

/-- The sum of a list, for the expected values. -/
def total (l : List Nat) : Nat := l.foldl (· + ·) 0

def natTy : Expr := mkConst ``Nat
def listTy (α : Expr) : Expr := mkApp (.const ``List [0]) α

/-- The list literal `[e₁, …, eₙ] : List α`. -/
def listLit (α : Expr) (es : List Expr) : Expr :=
  es.foldr (fun e acc => mkApp3 (.const ``List.cons [0]) α e acc)
    (mkApp (.const ``List.nil [0]) α)

def natList (xs : List Nat) : Expr := listLit natTy (xs.map mkRawNatLit)

/-- Adds the opaque definition `n : ty := v`. -/
def addData (n : Name) (ty v : Expr) : MetaM Unit :=
  addDecl <| .defnDecl
    { name := n, levelParams := [], type := ty, value := v, hints := .opaque, safety := .safe }

-- The data must exist before the rows below, whose quotations refer to them.
#eval show MetaM Unit from do
  addData `nums (listTy natTy) (natList numVals)
  addData `bigNums (listTy natTy) (natList bigNumVals)
  let chunks := (List.range 200).map fun i => natList (numVals.extract (10 * i) (10 * i + 10))
  addData `chunks (listTy (listTy natTy)) (listLit (listTy natTy) chunks)
  let pairTy := mkApp2 (.const ``Prod [0, 0]) natTy natTy
  let pair (x : Nat) := mkApp4 (.const ``Prod.mk [0, 0]) natTy natTy (mkRawNatLit x)
    (mkRawNatLit (x + 1))
  addData `pairs (listTy pairTy) (listLit pairTy (numVals.map pair))

/-! ### Harness -/

/-- The kernel alone checks `lhs = rhs : ty` by `Eq.refl rhs`: minimum of 5 runs, in µs. Throws,
with `label`, if the kernel rejects it. -/
def timeStmt (label : String) (ty lhs rhs : Expr) : MetaM Nat := do
  let stmt := mkApp3 (mkConst ``Eq [1]) ty lhs rhs
  let decl := Declaration.thmDecl
    { name := `coreTwinsBench, levelParams := [], type := stmt,
      value := mkApp2 (mkConst ``Eq.refl [1]) ty rhs }
  let env ← getEnv
  let mut best := 1000000000000
  for _ in [0:5] do
    let t0 ← IO.monoNanosNow
    if let .error e := env.toKernelEnv.addDeclCore 0 100000 decl none then
      throwError "{label}: the kernel rejected the statement: {e.toMessageData {}}"
    let t1 ← IO.monoNanosNow
    best := min best (t1 - t0)
  return best / 1000

/-- One measurement: `lhs` elaborated, with `fns` and with their twins, against `value`. -/
structure Row where
  label : String
  fns : List Name
  lhs : TermElabM Term
  value : Expr

def N (n : Nat) : Expr := mkRawNatLit n
def B (b : Bool) : Expr := toExpr b

/-- `num / den` with two decimals. -/
def ratio (num den : Nat) : String :=
  let h := (num * 100 + den / 2) / max den 1
  let frac := toString (h % 100)
  s!"{h / 100}.{if frac.length < 2 then "0" ++ frac else frac}"

/-- Elaborates a left-hand side and puts its `Nat` arithmetic in kernel spelling. -/
def elabLhs (lhs : TermElabM Term) : TermElabM Expr := do
  let e ← elabTerm (← lhs) none
  synthesizeSyntheticMVarsNoPostponing
  KernelReduce.unfoldCarrierProjs (← instantiateMVars e)

/-- `List.foldl.raw (fun a x => a + call x) 0 data`. -/
def loop1 (data : Name) (call : Term → TermElabM Term) : TermElabM Term := do
  let x := mkIdent `x
  `(List.foldl.raw (fun a $x:ident => a + $(← call x)) 0 $(mkIdent data))

/-- If `e` is a loop over one of the data lists (`loop1`, `loop4`), the time of the empty loop
over that list. -/
def emptyLoop? (e : Expr) : TermElabM (Option Nat) := do
  unless e.isAppOfArity ``List.foldl.raw 5 do return none
  let .const data _ := e.appArg! | return none
  let sum ← if data == `nums then pure (total numVals) else if data == `bigNums then
    pure (total bigNumVals) else return none
  let base ← elabLhs (loop1 data pure)
  return some (← timeStmt s!"empty loop over {data}" natTy base (mkRawNatLit sum))

/-- Times one row and prints its line; returns whether the twin was under 1.2 times faster (net of
the empty loop for a loop row; never for the baseline). -/
def Row.run (r : Row) : TermElabM Bool := do
  let e ← elabLhs r.lhs
  let twin := e.replace fun
    | .const c ls => if r.fns.contains c then some (.const (c ++ `raw) ls) else none
    | _ => none
  if !r.fns.isEmpty && twin == e then
    throwError "{r.label}: none of {r.fns} occurs in the statement"
  let ty ← inferType e
  let tc ← timeStmt r.label ty e r.value
  let tt ← timeStmt r.label ty twin r.value
  if r.fns.isEmpty then
    IO.println s!"| {r.label} | {tc} | {tt} | {ratio tc tt} | |"
    return false
  let some base ← emptyLoop? e
    | IO.println s!"| {r.label} | {tc} | {tt} | {ratio tc tt} | |"
      return 10 * tc < 12 * tt
  let (nc, nt) := (tc - base, tt - base)
  IO.println s!"| {r.label} | {tc} | {tt} | {ratio tc tt} | {ratio nc nt} |"
  return 10 * nc < 12 * nt

/-- Prints the table of `rows`; returns the labels whose twin was under 1.2 times faster. -/
def runTable (title : String) (rows : List Row) : TermElabM (List String) := do
  IO.println s!"\n### {title}\n\n| function | core µs | twin µs | ratio | net |"
  IO.println "|---|---:|---:|---:|---:|"
  rows.filterMapM fun r => return if ← r.run then some r.label else none

/-- `List.foldl.raw (fun a x => a + call x + call x + call x + call x) 0 data`. -/
def loop4 (data : Name) (call : Term → TermElabM Term) : TermElabM Term := do
  let x := mkIdent `x
  let c ← call x
  `(List.foldl.raw (fun a $x:ident => a + $c + $c + $c + $c) 0 $(mkIdent data))

/-- `List.foldl.raw (fun a b => a + b) 0 l`: forces a list of numbers. -/
def sumOf (l : TermElabM Term) : TermElabM Term := do
  `(List.foldl.raw (fun a b => a + b) 0 $(← l))

/-! ### The functions of `KernelReduce/Core.lean` -/

def shipped : List Row := [
  ⟨"baseline loop", [], loop1 `nums pure, N (total numVals)⟩,
  -- `List`, on the whole list
  ⟨"List.length", [``List.length], `(Nat.beq (List.length nums) 2000), B true⟩,
  ⟨"List.foldl", [``List.foldl],
    `(Nat.beq (List.foldl (fun a b => a + b) 0 nums) $(quote (total numVals))), B true⟩,
  ⟨"List.foldr", [``List.foldr],
    `(Nat.beq (List.foldr (fun a b => a + b) 0 nums) $(quote (total numVals))), B true⟩,
  ⟨"List.all", [``List.all], `(List.all nums (fun x => x ≤ 1000)), B true⟩,
  ⟨"List.any", [``List.any], `(List.any nums (fun x => x == 5000)), B false⟩,
  ⟨"List.map", [``List.map], sumOf `(List.map (fun x => x + 1) nums),
    N (total (numVals.map (· + 1)))⟩,
  ⟨"List.filter", [``List.filter], sumOf `(List.filter (fun x => x ≤ 500) nums),
    N (total (numVals.filter (· ≤ 500)))⟩,
  ⟨"List.append", [``List.append], sumOf `(List.append nums nums), N (2 * total numVals)⟩,
  ⟨"List.reverseAux", [``List.reverseAux], sumOf `(List.reverseAux nums []),
    N (total numVals)⟩,
  ⟨"List.reverse", [``List.reverse], sumOf `(List.reverse nums), N (total numVals)⟩,
  ⟨"List.zipWith", [``List.zipWith], sumOf `(List.zipWith (fun a b => a + b) nums nums),
    N (2 * total numVals)⟩,
  ⟨"List.zip", [``List.zip], `(List.foldl.raw (fun a p => a + p.1) 0 (List.zip nums nums)),
    N (total numVals)⟩,
  ⟨"List.range", [``List.range], sumOf `(List.range 2000), N (total (List.range 2000))⟩,
  ⟨"List.replicate", [``List.replicate], sumOf `(List.replicate 2000 3), N 6000⟩,
  ⟨"List.take", [``List.take], sumOf `(List.take 1000 nums), N (total (numVals.take 1000))⟩,
  ⟨"List.drop", [``List.drop], sumOf `(List.drop 1000 nums), N (total (numVals.drop 1000))⟩,
  ⟨"List.getLast", [``List.getLast], `(List.getLast (7 :: nums) (List.cons_ne_nil _ _)),
    N numVals.getLast!⟩,
  ⟨"List.getLast?", [``List.getLast?], `(Option.getD.raw (List.getLast? nums) 0),
    N numVals.getLast!⟩,
  ⟨"List.getLastD", [``List.getLastD], `(List.getLastD nums 0), N numVals.getLast!⟩,
  ⟨"List.flatten", [``List.flatten], sumOf `(List.flatten chunks), N (total numVals)⟩,
  ⟨"List.flatMap", [``List.flatMap], sumOf `(List.flatMap (fun x => [x, x]) nums),
    N (2 * total numVals)⟩,
  ⟨"List.and", [``List.and], `(List.and (List.map.raw (fun x => x ≤ 1000) nums)), B true⟩,
  ⟨"List.or", [``List.or], `(List.or (List.map.raw (fun x => x == 5000) nums)), B false⟩,
  ⟨"List.find?", [``List.find?], `(Option.getD.raw (List.find? (fun x => x == 5000) nums) 0), N 0⟩,
  ⟨"List.countP", [``List.countP], `(List.countP (fun x => x ≤ 500) nums),
    N (numVals.countP (· ≤ 500))⟩,
  ⟨"List.takeWhile", [``List.takeWhile], sumOf `(List.takeWhile (fun x => x ≤ 1000) nums),
    N (total numVals)⟩,
  ⟨"List.dropWhile", [``List.dropWhile],
    `(List.length.raw (List.dropWhile (fun x => x ≤ 1000) nums)), N 0⟩,
  ⟨"List.unzip", [``List.unzip], sumOf `((List.unzip pairs).2),
    N (total (numVals.map (· + 1)))⟩,
  ⟨"List.zipIdx", [``List.zipIdx], `(List.foldl.raw (fun a p => a + p.2) 0 (List.zipIdx nums 0)),
    N (total (List.range 2000))⟩,
  ⟨"List.filterMap", [``List.filterMap], sumOf `(List.filterMap (fun x => some x) nums),
    N (total numVals)⟩,
  ⟨"List.partition", [``List.partition], sumOf `((List.partition (fun x => x ≤ 500) nums).1),
    N (total (numVals.filter (· ≤ 500)))⟩,
  ⟨"List.span", [``List.span], sumOf `((List.span (fun x => x ≤ 1000) nums).1),
    N (total numVals)⟩,
  ⟨"List.intersperse", [``List.intersperse], sumOf `(List.intersperse 0 nums),
    N (total numVals)⟩,
  ⟨"List.splitAt", [``List.splitAt], sumOf `((List.splitAt 1000 nums).1),
    N (total (numVals.take 1000))⟩,
  ⟨"List.dropLast", [``List.dropLast], sumOf `(List.dropLast nums), N (total numVals.dropLast)⟩,
  -- four calls per element
  ⟨"List.headD (x4)", [``List.headD], loop4 `nums fun x => `(List.headD [$x] 0),
    N (4 * total numVals)⟩,
  ⟨"List.head? (x4)", [``List.head?],
    loop4 `nums fun x => `(Option.getD.raw (List.head? [$x]) 0), N (4 * total numVals)⟩,
  ⟨"List.isEmpty (x4)", [``List.isEmpty],
    loop4 `nums fun x => `(Bool.toNat.raw (List.isEmpty [$x])), N 0⟩,
  -- `Nat`
  ⟨"Nat.pred (x4, big)", [``Nat.pred], loop4 `bigNums fun x => `(Nat.pred $x),
    N (4 * total (bigNumVals.map (· - 1)))⟩,
  ⟨"Nat.repeat", [``Nat.repeat], `(Nat.repeat (fun a => a + 3) 2000 0), N 6000⟩,
  ⟨"Nat.sqrt (x1, big)", [``Nat.sqrt], loop1 `bigNums fun x => `(Nat.sqrt $x),
    N (total (bigNumVals.map Nat.sqrt))⟩,
  ⟨"Nat.testBit (x4)", [``Nat.testBit],
    loop4 `nums fun x => `(Bool.toNat.raw (Nat.testBit $x 3)),
    N (4 * numVals.countP (·.testBit 3))⟩,
  ⟨"Nat.lcm (x4)", [``Nat.lcm], loop4 `nums fun x => `(Nat.lcm $x 12),
    N (4 * total (numVals.map (Nat.lcm · 12)))⟩,
  -- `Option`, `Bool`, `Prod`; the four calls of `map`, `bind` and `Prod.map` are nested
  ⟨"Option.getD (x4)", [``Option.getD], loop4 `nums fun x => `(Option.getD (some $x) 0),
    N (4 * total numVals)⟩,
  ⟨"Option.isSome (x4)", [``Option.isSome],
    loop4 `nums fun x => `(Bool.toNat.raw (Option.isSome (some $x))), N 8000⟩,
  ⟨"Option.isNone (x4)", [``Option.isNone],
    loop4 `nums fun x => `(Bool.toNat.raw (Option.isNone (some $x))), N 0⟩,
  ⟨"Option.any (x4)", [``Option.any],
    loop4 `nums fun x => `(Bool.toNat.raw (Option.any (fun y => y ≤ 1000) (some $x))),
    N 8000⟩,
  ⟨"Option.map (x4)", [``Option.map], loop1 `nums fun x =>
      `(Option.getD.raw (Option.map (fun y => y) (Option.map (fun y => y)
          (Option.map (fun y => y) (Option.map (fun y => y + 1) (some $x))))) 0),
    N (total (numVals.map (· + 1)))⟩,
  ⟨"Option.bind (x4)", [``Option.bind], loop1 `nums fun x =>
      `(Option.getD.raw (Option.bind (Option.bind (Option.bind (Option.bind (some $x) some)
          some) some) some) 0),
    N (total numVals)⟩,
  ⟨"Option.elim (x4)", [``Option.elim], loop4 `nums fun x => `(Option.elim (some $x) 0 id),
    N (4 * total numVals)⟩,
  ⟨"Bool.toNat (x4)", [``Bool.toNat], loop4 `nums fun x => `(Bool.toNat (Nat.ble $x 500)),
    N (4 * numVals.countP (· ≤ 500))⟩,
  ⟨"Prod.map (x4)", [``Prod.map], loop1 `nums fun x =>
      `((Prod.map id id (Prod.map id id (Prod.map id id (Prod.map (fun y => y + 1) id
          ($x, $x))))).1),
    N (total (numVals.map (· + 1)))⟩]

#eval show TermElabM Unit from do
  let slow ← runTable "Shipped in `KernelReduce/Core.lean`" shipped
  IO.println s!"\nShipped functions under 1.2 in this run: {if slow.isEmpty then "none" else
    ", ".intercalate slow}"

/-! ### The generic functions of `KernelReduce/Core.lean`, at `Nat`

Each through a tagged definition: `sumAt nums` (`List.sum` at the `Nat` instances) against
`sumAt.raw nums`. -/

@[kernel_reduce] def sumAt (l : List Nat) : Nat := l.sum
@[kernel_reduce] def elemAt (l : List Nat) : Bool := l.elem 5000
@[kernel_reduce] def containsAt (l : List Nat) : Bool := l.contains 5000
@[kernel_reduce] def countAt (l : List Nat) : Nat := l.count 3
@[kernel_reduce] def maxAt (l : List Nat) : Option Nat := l.max?
@[kernel_reduce] def minAt (l : List Nat) : Option Nat := l.min?

def shippedAtNat : List Row := [
  ⟨"List.sum", [``sumAt], `(sumAt nums), N (total numVals)⟩,
  ⟨"List.elem", [``elemAt], `(elemAt nums), B false⟩,
  ⟨"List.contains", [``containsAt], `(containsAt nums), B false⟩,
  ⟨"List.count", [``countAt], `(countAt nums), N (numVals.count 3)⟩,
  ⟨"List.max?", [``maxAt], `(Option.getD.raw (maxAt nums) 0), N (numVals.max?.getD 0)⟩,
  ⟨"List.min?", [``minAt], `(Option.getD.raw (minAt nums) 0), N (numVals.min?.getD 0)⟩]

#eval show TermElabM Unit from do
  let slow ← runTable "Shipped generic functions, through a tagged definition at `Nat`" shippedAtNat
  IO.println s!"\nShipped generic functions under 1.2 in this run: {if slow.isEmpty then "none"
    else ", ".intercalate slow}"

/-! ### Measured and left out

Tagged here, after the first table has run, so that it measures only the shipped twins. -/

attribute [kernel_reduce] Option.all Nat.blt Nat.fold Nat.foldRev Nat.all Nat.any

def leftOut : List Row := [
  ⟨"baseline loop", [], loop1 `nums pure, N (total numVals)⟩,
  ⟨"Option.all (x4)", [``Option.all],
    loop4 `nums fun x => `(Bool.toNat.raw (Option.all (fun y => y ≤ 1000) (some $x))),
    N 8000⟩,
  ⟨"Nat.blt (x4)", [``Nat.blt], loop4 `nums fun x => `(Bool.toNat.raw (Nat.blt $x 500)),
    N (4 * numVals.countP (· < 500))⟩,
  ⟨"Nat.fold (500)", [``Nat.fold], `(Nat.fold 500 (fun i _ acc => acc + i) 0),
    N (total (List.range 500))⟩,
  ⟨"Nat.foldRev (500)", [``Nat.foldRev], `(Nat.foldRev 500 (fun i _ acc => acc + i) 0),
    N (total (List.range 500))⟩,
  ⟨"Nat.all (500)", [``Nat.all], `(Nat.all 500 (fun i _ => i ≤ 5000)), B true⟩,
  ⟨"Nat.any (500)", [``Nat.any], `(Nat.any 500 (fun i _ => i == 5000)), B false⟩]

#eval show TermElabM Unit from do
  discard <| runTable "Measured and left out" leftOut
