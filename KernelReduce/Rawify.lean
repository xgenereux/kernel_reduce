module

public meta import Lean
public import KernelReduce.Lemmas
-- the recursion compilers' records of what they compiled (`isRecursiveDef`)
public meta import Lean.Elab.PreDefinition.WF.Eqns
public meta import Lean.Elab.PreDefinition.Structural.Eqns

/-!
# Rewriting a term into the kernel fragment

`rawify e` returns `e'` in kernel spelling and a proof of `e = e'`. First `redirect` replaces each
constant `c` that has a twin by it (`twinBase?`: `c.raw_def` exists, or `@[kernel_reduce!]` reached
`c` from this module), and `unfoldTwins` unfolds in place the generic twins called at `Nat`/`Bool`
instances. Then `Simp` with the lemmas of `KernelReduce.Lemmas` and `splitMatch?` (propositional)
alternates with `unfoldCarrierProjs` (definitional) until nothing changes, and `finalPass` turns
`cond`, `&&`, `||`, `!` into `Bool.rec`, structure matches into projections and `casesOn` into
`rec`.

The conclusion of a theorem and a hypothesis that stays a proposition only go through `redirect`
and the definitional passes, so they call the generic twins rather than unfolding them.

`leftovers` and `untwinnedCallees` find what the kernel would still evaluate slowly, and
`reportLeftovers` warns about it unless `kernel_reduce.leftovers` is `false`.
-/

public meta section

open Lean Meta Elab

namespace KernelReduce

/-- The rewrite rules of `rawify`. -/
private def rewriteLemmas : Array Name :=
  #[``decide_le_eq_ble, ``decide_lt_eq_ble, ``decide_ge_eq_ble, ``decide_gt_eq_ble,
    ``decide_eq_eq_beq, ``beq_eq_natBeq, ``bne_eq_natBeq, ``decide_bool_eq_true, ``decide_and_eq,
    ``decide_or_eq, ``decide_not_eq, ``ite_eq_cond, ``dite_eq_cond,
    ``decide_natLe_eq_ble, ``decide_natLt_eq_ble, ``decide_dvd_eq_beq, ``decide_exists_mul_eq_beq,
    ``decide_forall_lt_eq_rec, ``decide_exists_lt_eq_rec, ``decide_forall_le_eq_rec,
    ``decide_exists_le_eq_rec, ``decide_forall_mem_eq_rec, ``decide_exists_mem_eq_rec,
    ``decide_true_eq_bool, ``decide_bool_eq_false, ``decide_false_eq_bool, ``beq_true_eq,
    ``true_beq_eq, ``beq_false_eq, ``false_beq_eq]

/-- Rewrite lemmas tried after `rewriteLemmas`: equality of two Booleans, of which equality with
`true` or `false` (`decide (b = true) = b`, …) is the special case that should win. -/
private def lateRewriteLemmas : Array Name :=
  #[``decide_boolEq_eq_rec, ``beq_bool_eq_rec, ``bne_bool_eq_rec]

/-- The `simp` priority of `lateRewriteLemmas`, below the default priority (1000) of
`rewriteLemmas`. -/
private def lateRewritePrio : Nat := 100

/-- The most rounds `unfoldTwins` makes, each unfolding the generic twins called at carrier
instances one level deeper. -/
private def maxUnfoldRounds : Nat := 8

/-- The most rounds of `Simp` and the definitional passes `rawify` makes. Two or three happen in
practice; the bound only ensures termination. -/
private def maxRawifyRounds : Nat := 8

/-! ### Definitional passes -/

/-- Run `x` without ζ-reduction (`zeta`, `zetaDelta`): the user's `let`s stay. -/
private def withoutZeta {α : Type} (x : MetaM α) : MetaM α :=
  withConfig (fun c => { c with zeta := false, zetaDelta := false }) x

/-- Whether `e` is a proof or, with `types`, a type: a term the kernel does not evaluate. `false`
when that cannot be decided. -/
private def isProofOrType (e : Expr) (types : Bool := false) : MetaM Bool :=
  try
    let p ← isProof e
    if types then return p || (← isType e) else return p
  catch _ => pure false

/-- The carriers whose instances we unfold: the ones the kernel computes with natively. -/
private def isCarrier (t : Expr) : MetaM Bool := do
  let t := (← whnfR (← instantiateMVars t)).consumeMData
  return t.isConstOf ``Nat || t.isConstOf ``Bool

/-- Unfold `e` if it is a class projection all of whose type parameters are carriers. -/
private def unfoldCarrierProj? (e : Expr) : MetaM (Option Expr) := do
  let .const fn _ := e.getAppFn | return none
  let some info ← getProjectionFnInfo? fn | return none
  unless info.fromClass do return none
  let args := e.getAppArgs
  if args.size ≤ info.numParams then return none
  for a in args[:info.numParams] do
    if (← inferType a).isSort && !(← isCarrier a) then return none
  unfoldProjInst? e

/-- Unfold carrier instance projections everywhere; definitionally equal to the input. Proofs are
left alone: the `Nat.AtLeastTwo` proof inside a numeral `(2 : ℝ)` mentions `0 + 2`, and rewriting
it would make that numeral differ syntactically from every other `(2 : ℝ)`. -/
def unfoldCarrierProjs (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    if e.isApp || e.isConst then
      if ← isProofOrType e then return .done e
    if let some e' ← unfoldCarrierProj? e then return .visit e' else return .continue)

/-- `a && b ↦ Bool.rec false b a`, `a || b ↦ Bool.rec b true a`, `!a ↦ Bool.rec true false a`. -/
private def boolOpToRec? (e : Expr) : Option Expr :=
  let boolRec (f t c : Expr) : Expr :=
    mkApp4 (.const ``Bool.rec [1]) (.lam `_ (.const ``Bool []) (.const ``Bool []) .default) f t c
  if e.isAppOfArity ``and 2 then
    some <| boolRec (.const ``Bool.false []) e.appArg! e.appFn!.appArg!
  else if e.isAppOfArity ``or 2 then
    some <| boolRec e.appArg! (.const ``Bool.true []) e.appFn!.appArg!
  else if e.isAppOfArity ``not 1 then
    some <| boolRec (.const ``Bool.true []) (.const ``Bool.false []) e.appArg!
  else none

/-- Final definitional clean-up: `cond` and the Boolean connectives to `Bool.rec`,
`Nat.succ <literal>` to a literal, `casesOn` to `rec`, and a `match` that only takes a structure
apart to projections (`… r.1 … r.2 …`). This repeats `r`; the kernel's `whnf` cache evaluates
syntactically equal closed terms once per declaration. -/
def finalPass (e : Expr) : MetaM Expr :=
  withoutZeta <| Meta.transform e
    (pre := fun e => do
      if ← isMatcherApp e then
        let e' ← whnfCore e
        if e' != e then return .visit e'
      -- `T.casesOn t m₁ …` is a definition; unfold it to `T.rec (fun fields _ => m₁ fields) … t`
      if let .const c _ := e.getAppFn then
        if isCasesOnRecursor (← getEnv) c then
          if let some e' ← unfoldDefinition? e then return .visit (← Core.betaReduce e')
      return .continue)
    (post := fun e => do
      if e.isAppOfArity ``cond 4 then
        let #[α, c, t, f] := e.getAppArgs | return .continue
        let .const _ [u] := e.getAppFn | return .continue
        return .done <|
          mkApp4 (.const ``Bool.rec [u]) (.lam `_ (.const ``Bool []) α .default) f t c
      if let some e' := boolOpToRec? e then return .done e'
      if e.isAppOfArity ``Nat.succ 1 then
        if let some n := e.appArg!.rawNatLit? then return .done (mkRawNatLit (n + 1))
      return .continue)

/-- Normalise by β, projections of constructors and matchers on constructors, everywhere; no δ,
no ζ. -/
def reduceCore (e : Expr) : MetaM Expr :=
  withoutZeta <| Meta.transform e (pre := fun e => do
      let e' ← whnfCore e
      if e' != e then return .visit e' else return .continue)

/-- One step of `reduceMatch`. -/
private def reduceMatchStep (e : Expr) : MetaM TransformStep := do
  if e.isHeadBetaTarget then return .visit e.headBeta
  if let .proj _ i s := e then
    if let some v ← projectCore? s i then return .visit v
  if let .reduced e' ← reduceMatcher? e then return .visit e'
  return .continue

/-- Normalise by β, projections of constructor applications and matchers that reduce, everywhere.
Unlike `reduceCore` it leaves recursors and `casesOn` alone: after a case analysis only the match
has to go, and a recursor applied to explicit fuel must not be unrolled. -/
private def reduceMatch (e : Expr) : MetaM Expr :=
  withoutZeta <| Meta.transform e (pre := reduceMatchStep) (post := fun e => do
      match ← reduceMatchStep e with
      | .continue _ => return .done e
      | s => return s)

/-! ### Case analysis: a `match` on a variable becomes the recursor

The kernel unfolds a matcher to `T.casesOn` and then `T.rec` at each evaluation, so the twin has
`T.rec (fun x => τ) (fun fields… => a₁) … x` directly; the minor premise for `C` is the term with
`x` replaced by `C fields`, reduced. Several discriminants or nested patterns give nested
recursors, in the order the matcher analyses them. -/

/-- The inductive types whose recursor the tool writes out: one type (not mutual, not nested),
without indices. -/
private def plainInductive? (T : Name) : MetaM (Option InductiveVal) := do
  let some (.inductInfo iv) := (← getEnv).find? T | return none
  if iv.numIndices != 0 || iv.all.length != 1 || iv.numNested != 0 || iv.isUnsafe then return none
  return some iv

/-- For each constructor of `T`, in order: its name, its number of fields, and the number of
inductive hypotheses its minor premise of `T.rec` takes. -/
private def ctorShapes (iv : InductiveVal) : MetaM (Array (Name × Nat × Nat)) := do
  let recInfo ← getConstInfoRec (mkRecName iv.name)
  -- with the motive a variable, a minor premise's type ends in `motive (C fields)`
  forallBoundedTelescope recInfo.type (some (iv.numParams + 1)) fun _ rest =>
    forallBoundedTelescope rest (some iv.numCtors) fun ms _ => do
      let mut out := #[]
      for m in ms, ctor in iv.ctors do
        let nf := (← getConstInfoCtor ctor).numFields
        let n ← forallTelescope (← inferType m) fun zs _ => pure zs.size
        out := out.push (ctor, nf, n - nf)
      return out

/-- `T.rec params motive m₁ … mₖ`, where the minor premise of the `i`-th constructor `C` is
`fun fields ihs => mk i C fields ihs`. -/
def mkRecApp (iv : InductiveVal) (lvls : List Level) (params : Array Expr) (motive : Expr)
    (mk : Nat → Name → Array Expr → Array Expr → MetaM Expr) : MetaM Expr := do
  let mut f := mkApp (mkAppN (.const (mkRecName iv.name) lvls) params) motive
  let mut i := 0
  for (ctor, nf, nih) in ← ctorShapes iv do
    let .forallE _ d _ _ ← whnf (← inferType f)
      | throwError "kernel_reduce: unexpected type of `{mkRecName iv.name}`"
    let m ← forallBoundedTelescope d (some (nf + nih)) fun zs _ => do
      unless zs.size == nf + nih do
        throwError "kernel_reduce: unexpected minor premise of `{mkRecName iv.name}`"
      mkLambdaFVars zs (← mk i ctor (zs.extract 0 nf) (zs.extract nf zs.size))
    f := mkApp f m
    i := i + 1
  return f

/-- η-reduce `fun x => f x` to `f`, everywhere at the head of `e`'s leading binders, except where
`f x` is a recursor applied to its major premise `x`: a case `fun … a b => g … a b` becomes the
partial application `fun … => g …`, and `fun tab => T.rec … tab` stays. -/
def etaCase (env : Environment) : Expr → Expr
  | .lam n d b bi =>
    let b := etaCase env b
    match b with
    | .app f (.bvar 0) =>
      let isMajor := match f.getAppFn with
        | .const c _ => match env.find? c with
          | some (.recInfo rv) => f.getAppNumArgs == rv.getMajorIdx
          | _ => false
        | _ => false
      if f.hasLooseBVar 0 || isMajor then .lam n d b bi else f.lowerLooseBVars 1 1
    | _ => .lam n d b bi
  | e => e

/-- Case analysis of `e` on the variable `x : T …`: returns
`r := T.rec (fun x => τ) (fun fields _ => e[x := C fields], reduced and η-reduced) … x` and a proof
of `e = r` (by cases; each case is definitional).

Variables of `e` whose types depend on `x` are taken along in the motive, except those no case
uses: after `| a :: b :: l => … f (b :: l)` the tuple of results below the tail is one, and only
the result for the tail is used.

`none` if `T` is not `plainInductive?`, is a structure (`finalPass` uses projections) or a
proposition. -/
private def splitOn (x e : Expr) : MetaM (Option (Expr × Expr)) := do
  let xT ← whnf (← inferType x)
  let .const T us := xT.getAppFn | return none
  let some iv ← plainInductive? T | return none
  if (iv.ctors.length == 1 && !iv.isRec) || (← isProp xT) then return none
  let recInfo ← getConstInfoRec (mkRecName T)
  unless recInfo.levelParams.length == iv.levelParams.length + 1 do return none
  if (← x.fvarId!.getDecl).isLet then return none
  let τ ← inferType e
  -- the variables of `e` that depend on `x`, in the order of the context
  let lctx ← getLCtx
  let mut deps : Array Expr := #[]
  for y in (collectFVars (collectFVars {} e) τ).fvarIds.qsort
      (fun a b => (lctx.get! a).index < (lctx.get! b).index) do
    if y == x.fvarId! then continue
    let d := lctx.get! y
    let on (t : Expr) : Bool := t.containsFVar x.fvarId! || deps.any (t.containsFVar ·.fvarId!)
    if d.isLet then
      if on d.type || on d.value then return none
    else if on (← instantiateMVars d.type) then
      deps := deps.push (mkFVar y)
  let params := xT.getAppArgs
  let at_ (t : Expr) (ctor : Name) (fields : Array Expr) : Expr :=
    t.replaceFVar x (mkAppN (.const ctor us) (params ++ fields))
  let lvls := (← getLevel (← mkForallFVars deps τ)) :: us
  let eFn ← mkLambdaFVars deps e
  -- the case of a constructor, under the binders `ds'` of `deps`
  let case {α} (ctor : Name) (fields : Array Expr) (k : Array Expr → Expr → MetaM α) : MetaM α :=
    lambdaBoundedTelescope (at_ eFn ctor fields) deps.size fun ds' body => do
      k ds' (← reduceMatch body)
  -- which of `deps` a case uses
  let mut keep := deps.map fun _ => false
  if !deps.isEmpty then
    let used ← IO.mkRef keep
    discard <| mkRecApp iv lvls params (← mkLambdaFVars #[x] (← mkForallFVars deps τ))
      fun _ ctor fields _ => case ctor fields fun ds' body => do
        used.modify fun u => u.mapIdx fun i b => b || body.containsFVar ds'[i]!.fvarId!
        mkLambdaFVars ds' body
    keep ← used.get
    -- and those the type, or the type of one that is kept, mentions
    for i in (List.range deps.size).reverse do
      let fv := deps[i]!.fvarId!
      let mut needed := τ.containsFVar fv
      for j in [i + 1 : deps.size] do
        if keep[j]! && (← instantiateMVars (← inferType deps[j]!)).containsFVar fv then
          needed := true
      if needed then keep := keep.set! i true
  let kept (ds : Array Expr) : Array Expr :=
    (ds.zip keep).filterMap fun (d, b) => if b then some d else none
  let motive ← mkLambdaFVars #[x] (← mkForallFVars (kept deps) τ)
  let lvls := (← getLevel (← mkForallFVars (kept deps) τ)) :: us
  let r := mkAppN (mkApp (← mkRecApp iv lvls params motive fun _ ctor fields _ =>
    case ctor fields fun ds' body => do
      return etaCase (← getEnv) (← mkLambdaFVars (kept ds') body)) x) (kept deps)
  let stmt ← mkForallFVars deps (← mkEq e r)
  let prf ← mkRecApp iv (Level.zero :: us) params (← mkLambdaFVars #[x] stmt)
    fun _ ctor fields _ =>
      forallBoundedTelescope (at_ stmt ctor fields) deps.size fun ds' eq => do
        let some (_, lhs, _) := eq.eq? | throwError "kernel_reduce: unexpected case statement"
        mkLambdaFVars ds' (← mkExpectedTypeHint (← mkEqRefl lhs) eq)
  return some (r, mkAppN (mkApp prf x) deps)

/-- `splitOn` for a discriminant `d` that need not be a variable: the occurrences of `d` in `e` are
abstracted first. -/
private def splitAt (d e : Expr) : MetaM (Option (Expr × Expr)) := do
  if d.isFVar then return ← splitOn d e
  let eAbs ← kabstract e d
  unless eAbs.hasLooseBVars do return none
  withLocalDeclD `x (← inferType d) fun y => do
    let e' := eAbs.instantiate1 y
    unless ← isTypeCorrect e' do return none
    let some (r, prf) ← splitOn y e' | return none
    return some (r.replaceFVar y d, prf.replaceFVar y d)

/-- If `e` is a matcher application that does not reduce, the term whose constructor it is waiting
for: the major premise of the recursor its unfolding is stuck at. -/
private def stuckMajor? (e : Expr) : MetaM (Option Expr) := do
  let .stuck aux ← withReducible (reduceMatcher? e) | return none
  let .const rn _ := aux.getAppFn | return none
  let some (.recInfo rv) := (← getEnv).find? rn | return none
  return aux.getAppArgs[rv.getMajorIdx]?

/-- The conversion of one stuck `match`, for `Simp`: `e` is `fun ys => m` (`ys` may be empty). The
case analysis goes under the last of the `ys` the discriminant mentions and takes the later
binders into its motive (`fun y₁ => T.rec (fun _ => Y₂ → τ) … y₁`), so that a minor premise can be
η-reduced to a partial application. -/
private def splitMatch? (e : Expr) : MetaM (Option Simp.Result) :=
  lambdaTelescope e fun ys body => do
    unless ← isMatcherApp body do return none
    let some d ← stuckMajor? body | return none
    let mut j := 0
    for h : i in [0:ys.size] do
      if d.containsFVar ys[i].fvarId! then j := i + 1
    let outer := ys.extract 0 j
    let some (r, prf) ← splitAt d (← mkLambdaFVars (ys.extract j ys.size) body) | return none
    let mut p := prf
    for y in outer.reverse do
      p ← mkFunExt (← mkLambdaFVars #[y] p)
    return some { expr := ← mkLambdaFVars outer r, proof? := some p }

/-- `Simp` methods that only convert matches (`splitMatch?`). -/
def splitMethods : Simp.Methods :=
  { pre := fun e => do
      if let some r ← splitMatch? e then return .visit r else return .continue }

/-- The `Simp` configuration of every pass: rewrite only. No ζ (keep the user's `let`s), no ι or
projection reduction (either would unroll a recursor applied to explicit fuel). -/
def simpConfig : Simp.Config :=
  { zeta := false, zetaUnused := false, iota := false, proj := false }

/-! ### The conversion -/

/-- `f.raw`, the twin of the definition or theorem `f`. -/
def rawName (n : Name) : Name := n ++ `raw
/-- `f.raw_eq : ∀ xs, f.raw xs = f xs`. -/
def rawEqName (n : Name) : Name := n ++ `raw_eq
/-- `f.raw_def : f.raw = f`. Its presence is what marks `f` as having a twin (`redirect`). -/
def rawDefName (n : Name) : Name := n ++ `raw_def
/-- `T.ok`, the packed check of the theorem `T`. -/
def okName (n : Name) : Name := n ++ `ok

/-- The base of the names of the twin `@[kernel_reduce!]` generates for an imported `c`:
`KernelReduce.Reach.<this module>.c`, so that two modules that both reach `c` can be imported
together. -/
def reachBase (mainModule c : Name) : Name := `KernelReduce.Reach ++ mainModule ++ c

/-- The base `b` of the names of the twin of `c`, if any (`b.raw`, `b.raw_eq`,
`b.raw_def : b.raw = c`): `c` itself if `c.raw_def` exists (generated or handwritten), else
`reachBase` if this module reached `c`. Every lookup of a twin goes through this function. -/
def twinBase? (c : Name) : CoreM (Option Name) := do
  let env ← getEnv
  if env.contains (rawDefName c) then return some c
  let b := reachBase env.mainModule c
  if env.contains (rawDefName b) then return some b
  return none

/-- Replace every occurrence of the constant `c` (with its levels) in `e` by `cRaw`, by
`congrArg (fun z => e[c := z]) (c.raw_def).symm`. `none` if that is not type correct: `c` occurs
in a type a subterm must have (`List.length` in the instance argument of `l[i]?`) or in the type
of `e`. -/
private def redirectAll? (e c cRaw rawDef : Expr) : MetaM (Option Expr) := do
  try
    let next := e.replace fun t => if t == c then some cRaw else none
    let motive ← withLocalDeclD `z (← inferType c) fun z => do
      mkLambdaFVars #[z] (e.replace fun t => if t == c then some z else none)
    unless ← isTypeCorrect motive do return none
    let step ← mkExpectedTypeHint (← mkCongrArg motive (← mkEqSymm rawDef)) (← mkEq e next)
    unless ← isTypeCorrect step do return none
    return some step
  catch _ => return none

/-- Replace the occurrences of `c` in `e` that can be replaced, by `Simp` with the single rewrite
`c = cRaw`: its congruence lemmas keep fixed the arguments that other arguments or the type depend
on. Returns the result and a proof of `e = result`, or `none` if nothing changes or something
fails. -/
private def redirectSome? (e rawDef : Expr) : MetaM (Option (Expr × Expr)) := do
  try
    let thms ← ({} : SimpTheorems).add (.stx (← mkFreshId) .missing) #[] (← mkEqSymm rawDef)
      (post := false)
    let ctx ← Simp.mkContext (config := simpConfig) (simpTheorems := #[thms])
      (congrTheorems := ← getSimpCongrTheorems)
    let (r, _) ← Simp.main e ctx (methods := Simp.mkDefaultMethodsCore #[])
    let some p := r.proof? | return none
    if r.expr == e then return none
    let step ← mkExpectedTypeHint p (← mkEq e r.expr)
    unless ← isTypeCorrect step do return none
    return some (r.expr, step)
  catch _ => return none

/-- Redirect every constant that has a twin to it. Returns `e'` and a proof of `e = e'`. Each
constant is replaced everywhere at once if that is type correct (`redirectAll?`), else where it
can be (`redirectSome?`), staying in the types that mention it. -/
def redirect (e : Expr) : MetaM (Expr × Expr) := do
  let mut cur := e
  let mut prf ← mkEqRefl e
  -- the constants already dealt with, with their levels: those that remain stay
  let mut done : Array Expr := #[]
  repeat
    let mut bases : NameMap Name := {}
    for n in cur.getUsedConstants do
      if let some b ← twinBase? n then bases := bases.insert n b
    let some c := cur.find? fun t =>
        t.isConst && bases.contains t.constName! && !done.contains t
      | break
    done := done.push c
    let .const n ls := c | break
    let some b := bases.find? n | break
    let rawDef := mkConst (rawDefName b) ls
    let cRaw := mkConst (rawName b) ls
    if let some step ← redirectAll? cur c cRaw rawDef then
      prf ← mkEqTrans prf step
      cur := cur.replace fun t => if t == c then some cRaw else none
    else if let some (next, step) ← redirectSome? cur rawDef then
      prf ← mkEqTrans prf step
      cur := next
  return (cur, prf)

/-! ### Call-site specialisation -/

/-- For each leading binder of the type `t`, whether it is instance-implicit. -/
private def instBinders (t : Expr) : MetaM (Array Bool) :=
  forallTelescopeReducing t fun xs _ =>
    xs.mapM fun x => return (← x.fvarId!.getBinderInfo).isInstImplicit

/-- If `e` is a twin `b.raw` with class arguments, applied at least up to its last instance
argument, these closed and one of them an instance over a carrier (`Add Nat`, `BEq Nat`, …): the
twin's body instantiated at the arguments of `e`. `none` if the body is not visible in the current
exporting scope, or if it binds class arguments again (a fuel twin). -/
private def unfoldTwinAt? (e : Expr) : MetaM (Option Expr) := do
  let .const c ls := e.getAppFn | return none
  let .str b "raw" := c | return none
  unless (← getEnv).contains (rawDefName b) do return none
  let some (.defnInfo defn) := (← getEnv).find? c | return none
  let isInst ← instBinders defn.type
  -- the last instance-implicit binder
  let some k := (Array.range isInst.size).reverse.find? (isInst[·]!) | return none
  let args := e.getAppArgs
  unless args.size > k do return none
  let pre := args.extract 0 (k + 1)
  unless pre.all fun a => !a.hasFVar && !a.hasLooseBVars && !a.hasMVar do return none
  let overCarrier ← (pre.zip isInst).anyM fun (a, inst) => do
    unless inst do return false
    (← inferType a).getAppArgs.anyM fun t => return (← inferType t).isSort && (← isCarrier t)
  unless overCarrier do return none
  let body := (defn.value.instantiateLevelParams defn.levelParams ls).beta args
  -- A fuel twin passes its class arguments through `Nat.rec` and its step binds them again, so
  -- unfolding it would leave the class operations unconverted.
  if (body.find? fun t => (t.isLambda || t.isForall) && t.binderInfo.isInstImplicit).isSome then
    return none
  return some body

/-- Unfold in place the twins called at instances over a carrier (`unfoldTwinAt?`), so that the
conversion reaches their class operations: `List.sum.raw` at `Nat` becomes
`List.foldr.raw (fun x1 x2 => x1 + x2) 0 l`. Definitionally equal to the input; repeated while
something unfolds, at most `rounds` times; proofs left alone. The result is not redirected: the
base case of a fuel twin is the function itself, and redirecting it would give the twin back. -/
private def unfoldTwins (e : Expr) (rounds : Nat := maxUnfoldRounds) : MetaM Expr := do
  let mut cur := e
  for _ in [0:rounds] do
    let next ← Meta.transform cur (pre := fun t => do
      unless t.isApp || t.isConst do return .continue
      if ← isProofOrType t then return .done t
      if let some t' ← (try unfoldTwinAt? t catch _ => pure none) then return .done t'
      return .continue)
    if next == cur then break
    cur := next
  return cur

/-- The simp set of `rewriteSimpSet`, once it has been built in this process. -/
private initialize rewriteSimpSetRef : IO.Ref (Option SimpTheorems) ← IO.mkRef none

/-- The rewrite lemmas as a simp set, `lateRewriteLemmas` at a lower priority. Built once per
process: it depends only on `KernelReduce.Lemmas`, and building it is close to half the cost of
converting a small term. -/
private def rewriteSimpSet : MetaM SimpTheorems := do
  if let some thms ← rewriteSimpSetRef.get then return thms
  let mut thms : SimpTheorems := {}
  for n in rewriteLemmas do
    thms ← thms.addConst n
  for n in lateRewriteLemmas do
    thms ← thms.addConst n (prio := lateRewritePrio)
  rewriteSimpSetRef.set (some thms)
  return thms

/-- Rewrite `e` into the kernel fragment. Returns `e'` and a proof of `e = e'`. With
`unfold := false`, the twins called at carrier instances are not unfolded (`unfoldTwins`). -/
def rawify (e : Expr) (unfold : Bool := true) : MetaM (Expr × Expr) := do
  let thms ← rewriteSimpSet
  let ctx ← Simp.mkContext (config := simpConfig)
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  -- the rewrite lemmas, and before them the conversion of matches
  let methods := { Simp.mkDefaultMethodsCore #[] with
    pre := fun e => do
      if let some r ← splitMatch? e then return .visit r else Simp.preDefault #[] e }
  let (start, prf₀) ← redirect e
  -- definitional: the next proof starts from the unfolded term, and the kernel unfolds the
  -- twins to check that it continues `prf₀`
  let mut cur ← if unfold then unfoldTwins start else pure start
  let mut prf := prf₀
  -- A definitional pass can uncover work for `Simp` (an instance that unfolds to an `if`) and
  -- conversely.
  for _ in [0:maxRawifyRounds] do
    let r ← try pure (← Simp.main cur ctx (methods := methods)).1 catch ex =>
      logWarning m!"kernel_reduce: `simp` failed on{indentExpr cur}\nso the comparisons, `if`s and \
        matches of this term are left as written. The error was:{indentD ex.toMessageData}"
      pure { expr := cur }
    let next ← unfoldCarrierProjs r.expr
    if next == cur then break
    if let some p := r.proof? then
      prf ← mkEqTrans prf (← mkExpectedTypeHint p (← mkEq cur r.expr))
    cur := next
  return (← finalPass cur, prf)

end KernelReduce

/-! ### Leftovers: what the conversion did not reach -/

/-- `set_option kernel_reduce.leftovers false` turns off the warnings of `reportLeftovers` and the
warning of `mkRaw` on a recursion it could not make direct or fuel. -/
register_option kernel_reduce.leftovers : Bool := {
  defValue := true
  descr := "kernel_reduce: warn when a generated twin keeps terms that the kernel evaluates by \
    unfolding (`decide`, `if`, a `match`, `casesOn`, a `Nat`/`Bool` instance projection), calls \
    a function without a twin that runs a compiled recursion, or is the twin of a compiled \
    recursion that could not be made direct or fuel"
}

namespace KernelReduce

/-- Whether `e` is something the twin was meant to have removed: `decide`, `ite`, `dite`, a
matcher, a `casesOn`, or a `Nat`/`Bool` instance projection. -/
private def isLeftover (e : Expr) : MetaM Bool := do
  let .const c _ := e.getAppFn | return false
  if c == ``Decidable.decide || c == ``ite || c == ``dite then return true
  if isCasesOnRecursor (← getEnv) c then return true
  if ← isMatcherApp e then return true
  return (← try unfoldCarrierProj? e catch _ => pure none).isSome

/-- The maximal subterms of `e` that satisfy `isLeftover`, without repetitions, as messages in
their own local context (they may mention bound variables). Proofs and types are not looked into:
the kernel does not evaluate them. -/
def leftovers (e : Expr) : MetaM (Array MessageData) := do
  let found ← IO.mkRef (#[] : Array (Format × MessageData))
  discard <| Meta.transform e (pre := fun t => do
    unless t.isApp || t.isConst do return .continue
    if ← isProofOrType t (types := true) then return .done t
    unless ← isLeftover t do return .continue
    -- two occurrences under different binders are different terms that print the same
    let shown ← ppExpr t
    unless (← found.get).any (·.1.pretty == shown.pretty) do
      found.modify (·.push (shown, ← addMessageContext m!"{t}"))
    return .done t)
  return (← found.get).map (·.2)

/-! ### Callees without a twin -/

/-- The functions the kernel evaluates on literals by GMP (those of `reduceNat?` in
`Lean/Meta/WHNF.lean`, and `Nat.succ`): a twin would replace GMP by a loop, so they are never
pointed out. Not `Nat.log2`: the kernel evaluates its `Nat.rec` definition step by step (23 s for
`Nat.log2 (2 ^ 100000)` on 4.35.0). -/
private def kernelNatFns : Array Name :=
  #[``Nat.succ, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.gcd, ``Nat.beq,
    ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight, ``Nat.pow]

/-- Functions whose twins were measured not to be faster (see `KernelReduce.Core`): never pointed
out, never reached by `@[kernel_reduce!]`. -/
private def measuredNoGain : Array Name :=
  #[``Nat.fold, ``Nat.foldRev, ``Nat.all, ``Nat.any]

/-- Whether `c` is a definition by structural or well-founded recursion (the compilers' exported
records, so also for an imported `c`), or calls `brecOn` or `WellFounded.fix` itself. A definition
written with `T.rec` (`Nat.log2`) is not: it already has the form a twin would give it. -/
private def isRecursiveDef (c : Name) : MetaM Bool := do
  let env ← getEnv
  if (Elab.Structural.eqnInfoExt.find? env c).isSome then return true
  if (Elab.WF.eqnInfoExt.find? env c).isSome then return true
  let some (.defnInfo info) := env.find? c | return false
  return info.value.getUsedConstants.any fun n =>
    isBRecOnRecursor env n || n == ``WellFounded.fix || n == ``WellFounded.Nat.fix

/-- The definitions the kernel unfolds when it evaluates `e` (outside proofs and types), except
those never worth a twin of their own: instances, projections, matchers, auxiliary recursors,
`kernelNatFns`, `measuredNoGain`, `allStep`/`anyStep`. -/
private def evaluatedDefs (e : Expr) : MetaM (Array Name) := do
  let found ← IO.mkRef (#[] : Array Name)
  let env ← getEnv
  discard <| Meta.transform e (pre := fun t => do
    unless t.isApp || t.isConst do return .continue
    if ← isProofOrType t (types := true) then return .done t
    let .const c _ := t | return .continue
    let some (.defnInfo _) := env.find? c | return .done t
    if (← found.get).contains c || kernelNatFns.contains c || measuredNoGain.contains c ||
        c == ``allStep || c == ``anyStep ||
        isAuxRecursor env c || isNoConfusion env c || (← isMatcher c) || isInstanceCore env c ||
        (← getProjectionFnInfo? c).isSome then
      return .done t
    found.modify (·.push c)
    return .done t)
  found.get

/-- Whether `c`, not recursive itself, calls a recursive definition when unfolded, directly or
through others (`List.sum` is `List.foldr (· + ·) 0`). A callee with a twin counts too: the body of
`c` calls the function, not the twin. `seen` memoises; a definition under inspection counts as
`false` meanwhile. -/
private partial def reachesRecursion (c : Name) (seen : IO.Ref (NameMap Bool)) : MetaM Bool := do
  if let some b := (← seen.get).find? c then return b
  seen.modify (·.insert c false)
  let some (.defnInfo info) := (← getEnv).find? c | return false
  let mut r := false
  for d in ← evaluatedDefs info.value do
    if (← isRecursiveDef d) || (← reachesRecursion d seen) then
      r := true
      break
  seen.modify (·.insert c r)
  return r

/-- The functions the terms `es` call that have no twin and run a compiled recursion
(`isRecursiveDef`, `reachesRecursion`). For the terms of a twin of `some root`, not `root` and the
auxiliaries under its name: a fuel recursion's base case is `root` itself. (`kernel_decide` passes
`none`.) -/
def untwinnedCallees (root : Option Name) (es : Array Expr) : MetaM (Array Name) := do
  let seen ← IO.mkRef ({} : NameMap Bool)
  let mut out := #[]
  for e in es do
    for c in ← evaluatedDefs e do
      if out.contains c || root.any (·.isPrefixOf c) || (← twinBase? c).isSome then continue
      -- a twin `p.raw`: what it calls was looked at when it was generated
      if let .str p "raw" := c then
        if (← twinBase? p) == some p then continue
      if (← isRecursiveDef c) || (← reachesRecursion c seen) then out := out.push c
  return out

/-- The number of leftovers a warning or error shows; the others are counted. -/
def shownLeftovers : Nat := 3

/-- The number of functions without a twin a warning names; the others are counted. -/
private def shownCallees : Nat := 5

/-- What `mkRaw` or `mkRawThm` generated. -/
structure Generated where
  /-- the twins to search for leftovers and callees without a twin (`reportLeftovers`), with their
  terms: the value of a twin, the Boolean checks of a theorem -/
  twins : Array (Name × Array Expr) := #[]
  /-- for each definition that got the twin of its compiled recursion, why -/
  fallbacks : Array MessageData := #[]

/-- Warn, once, if the terms `es` keep `leftovers` (the first `shownLeftovers` shown) or call the
`untwinnedCallees` of `root` (the first `shownCallees` named, with the remedy), unless
`kernel_reduce.leftovers` is `false`. What differs between the attribute and `kernel_decide`:
`tool` starts the warning, `subject` is what keeps or calls them (`` `f.raw` ``, the check), and
`remedy cmd` is the sentence that says how to generate the missing twins, given the command
`` `attribute [kernel_reduce] g₁ g₂ …` `` for the functions named. For `@[kernel_reduce!]`,
`reach? = some (failed, more)`: why each function got no twin, and the untwinned callees of the
twins it generated; those are named with the reasons, and no remedy is suggested. -/
def reportLeftovers (tool : String) (subject : MessageData) (remedy : MessageData → MessageData)
    (root : Option Name) (es : Array Expr)
    (reach? : Option (NameMap MessageData × Array Name) := none) :
    MetaM Unit := do
  unless kernel_reduce.leftovers.get (← getOptions) do return
  let mut found : Array MessageData := #[]
  let mut seen : Array String := #[]
  for e in es do
    for m in ← leftovers e do
      -- the checks of a theorem can repeat a term
      let s ← m.toString
      unless seen.contains s do
        seen := seen.push s; found := found.push m
  let mut callees ← untwinnedCallees root es
  if let some (_, more) := reach? then
    for c in more do
      unless callees.contains c || (← twinBase? c).isSome do callees := callees.push c
  if found.isEmpty && callees.isEmpty then return
  let first := if found.isEmpty then m!"" else
    let shown := found.extract 0 shownLeftovers
    let more := if found.size > shownLeftovers then
      m!"\n… and {found.size - shownLeftovers} more" else m!""
    m!"{subject} keeps terms that the kernel evaluates by unfolding instances, matchers or \
      `Decidable` values, which is slow:\
      {MessageData.joinSep (shown.toList.map indentD) m!""}{more}\n"
  let second := if callees.isEmpty then m!"" else
    let names := callees.extract 0 shownCallees
    let more := if callees.size > shownCallees then
      m!" and {callees.size - shownCallees} more" else m!""
    let calls := if found.isEmpty then m!"{subject} calls" else m!"It also calls"
    match reach? with
    | none =>
      let names := names.map privateToUserName
      let list := MessageData.joinSep (names.toList.map fun n => m!"`{n}`") m!", "
      let cmd := m!"`attribute [kernel_reduce] \
        {MessageData.joinSep (names.toList.map (m!"{·}")) m!" "}`"
      m!"{calls} functions that have no twin and that the kernel evaluates by their compiled \
        recursion, which is slow: {list}{more}. {remedy cmd}\n"
    | some (failed, _) =>
      let list := MessageData.joinSep (names.toList.map fun c =>
        m!"`{privateToUserName c}` ({(failed.find? c).getD m!"not reached"})") m!"; "
      m!"{calls}, directly or through the twins generated for it, functions that have no twin \
        and that the kernel evaluates by their compiled recursion, which is slow. \
        `kernel_reduce!` could not generate their twins: {list}{more}.\n"
  logWarning m!"{tool}: {first}{second}\
    (`set_option kernel_reduce.leftovers false` turns this warning off)"
