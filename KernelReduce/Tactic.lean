module

public import KernelReduce.Thm
public meta import Lean.Elab.Tactic.ElabTerm

/-!
# The tactic `kernel_decide`

On a decidable goal `P` such as `2 * 3 ≤ 12`, `abstractValues` turns the maximal closed values
that contain a `Nat` literal into variables (the literal of a numeral, or a constructor application
such as `[1, 2, 3]`, one variable each). `conversionLemma` proves `∀ xs, b' = true → P'` with
`rawHyp?`, and `kernelCheck` proves `b' = true` at the values by `Eq.refl true` in an auxiliary
theorem the kernel checks at once (as `decide +kernel` does, with `Elab.async` off so that a
failure is an error of the tactic). On a goal `b = true` already in kernel spelling
(`inKernelSpelling`, a hypothesis of `T.raw`) only the last step runs.

The lemma is shared across the file when it mentions only imported constants: it is realized
from `kernelDecideAnchor` (`realizeConst`) in the environment just after the imports, under a
name derived from its statement (`sharedName`). Otherwise `mkAuxLemma` adds it once per
declaration. The conversion itself runs at each use. The tactic generates no twins; it warns
like the attribute (`warnLeftovers`).
-/

public section

/-- `kernel_decide` proves a decidable proposition by evaluating its kernel spelling in the kernel.

`T 3 4 12 (by kernel_decide)` proves the hypothesis `2 * 3 ≤ 12` of `T` by evaluating
`Nat.ble (Nat.mul 2 3) 12` with GMP, instead of unfolding the `Decidable` instance of `≤` as
`decide +kernel` does. The conversion is a lemma over the abstracted literals, checked once per
shape in a file (per declaration if the goal mentions a function of the current module). On a
goal `b = true` (a hypothesis of `T.raw`) it evaluates `b` directly, with no limit on its length,
unlike `Eq.refl true`. -/
syntax (name := KernelReduce.kernelDecide) "kernel_decide" : tactic

/-- The constant from which `kernel_decide` realizes its file-wide conversion lemmas: imported
wherever the tactic is used, so they are realized just after the imports. -/
def KernelReduce.kernelDecideAnchor : Unit := ()

end

public meta section

open Lean Meta Elab Tactic

namespace KernelReduce

/-- `set_option trace.kernel_reduce.kernel_decide true` shows the conversion lemma each use of
`kernel_decide` cites, and whether it was added or reused. -/
initialize registerTraceClass `kernel_reduce.kernel_decide

/-- The raw literal of a numeral `@OfNat.ofNat Nat (lit n) (instOfNatNat (lit n))`. `Nat` may be
under an `mdata` (a numeral elaborated as an argument of `Nat.ble`, whose parameters are
borrowed). -/
private def natNumeralLit? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appFn!.appArg!.consumeMData.isConstOf ``Nat then
    match e.appFn!.appArg!, e.appArg! with
    | l@(.lit (.natVal _)), i =>
      if i.isAppOfArity ``instOfNatNat 1 && i.appArg! == l then some l else none
    | _, _ => none
  else none

/-- The state of `collectValues`. -/
private structure ValueState where
  /-- `isValue` of the constructor applications looked at -/
  memo : Std.HashMap Expr Bool := {}
  /-- the subterms visited -/
  seen : Std.HashSet Expr := {}
  /-- the values found, in order of first occurrence -/
  values : Array Expr := #[]

/-- Whether `e` is a closed value: a raw `Nat` literal, a numeral, or a constructor application
whose fields are values (`[1, 2]`, `(3, true)`, `none`). Memoised, so a long list literal costs
one pass. -/
private partial def isValue (env : Environment) (e : Expr) : StateM ValueState Bool := do
  if e.hasLooseBVars || e.hasFVar || e.hasMVar then return false
  if e matches .lit (.natVal _) then return true
  if (natNumeralLit? e).isSome then return true
  let .const c _ := e.getAppFn | return false
  let some (.ctorInfo ci) := env.find? c | return false
  if e.getAppNumArgs != ci.numParams + ci.numFields then return false
  if let some b := (← get).memo[e]? then return b
  let mut ok := true
  for a in e.getAppArgs[ci.numParams:] do
    unless ← isValue env a do
      ok := false
      break
  modify fun s => { s with memo := s.memo.insert e ok }
  return ok

/-- The maximal values (`isValue`) of `e` that contain a raw `Nat` literal, without repetitions,
in order of first occurrence. A numeral is not one: the raw literal inside it is. -/
private partial def collectValues (env : Environment) (e : Expr) : StateM ValueState Unit := do
  if (← get).seen.contains e then return
  modify fun s => { s with seen := s.seen.insert e }
  if let some l := natNumeralLit? e then
    return ← collectValues env l
  let hasLit := (e.find? fun t => t matches .lit (.natVal _)).isSome
  unless hasLit do return
  if ← isValue env e then
    modify fun s => { s with values := s.values.push e }
    return
  match e with
  | .app f a => collectValues env f; collectValues env a
  | .lam _ t b _ | .forallE _ t b _ => collectValues env t; collectValues env b
  | .letE _ t v b _ => collectValues env t; collectValues env v; collectValues env b
  | .mdata _ b | .proj _ _ b => collectValues env b
  | _ => return

/-- `e` with the values `chosen[i]` replaced by `xs[i]`. The other values in `all` are left as they
are, including the values inside them. -/
private def replaceValues (e : Expr) (all : Std.HashSet Expr) (chosen : Std.HashMap Expr Expr) :
    Expr :=
  e.replace fun t =>
    if let some x := chosen[t]? then some x
    else if all.contains t then some t
    else none

/-- Abstract the values of `P` (`collectValues`) into variables and run `k` on the variables, their
values and the abstracted `P'`. If abstracting all is not type correct (a literal in a type or a
proof), the values are added one at a time, each kept if the result stays type correct. -/
private def abstractValues {α : Type} [Inhabited α] (P : Expr)
    (k : Array Expr → Array Expr → Expr → TermElabM α) : TermElabM α := do
  let env ← getEnv
  let values := ((collectValues env P).run {}).2.values
  let all := Std.HashSet.ofArray values
  let types ← values.mapM (inferType ·)
  let decls := types.mapIdx fun i t => (Name.mkSimple s!"x{i}", fun _ => pure t)
  withLocalDeclsD decls fun xs => do
    let mk (keep : Array Nat) : Expr :=
      replaceValues P all (Std.HashMap.ofList (keep.toList.map fun i => (values[i]!, xs[i]!)))
    let allIdx := Array.range values.size
    let mut keep := allIdx
    unless ← isTypeCorrect (mk allIdx) do
      keep := #[]
      for i in allIdx do
        if ← isTypeCorrect (mk (keep.push i)) then keep := keep.push i
    let P' := mk keep
    k (keep.map (xs[·]!)) (keep.map (values[·]!)) P'

/-- The level parameters of `es`, in the order in which the declaration being elaborated declares
them (as `decide +kernel` orders them). -/
private def lemmaLevels (es : Array Expr) : TermElabM (List Name) := do
  let used := es.foldl (fun s e => collectLevelParams s e) {} |>.params
  return (← Term.getLevelNames).reverse.filter used.contains

/-- The free variables of `e` and of the types of those, in the order of the local context. -/
private def closureFVars (e : Expr) : MetaM (Array Expr) := do
  -- `collectFVars` pushes a variable again when it meets it in another term, so the set is ours
  let mut seen : FVarIdSet := {}
  let mut todo := (collectFVars {} e).fvarIds
  while !todo.isEmpty do
    let mut next := #[]
    for x in todo do
      if seen.contains x then continue
      seen := seen.insert x
      next := next ++ (collectFVars {} (← instantiateMVars (← x.getType))).fvarIds
    todo := next
  return (← sortFVarIds seen.toArray).map mkFVar

/-- The check `b` at those of the values that are literals, for `leftovers`. A constructor value
(`[1, 2]`) stays a variable: its numerals are not leftovers, and a long list is more than
`leftovers` can traverse within `maxRecDepth`. -/
private def shownCheck (xs vals : Array Expr) (b : Expr) : MetaM Expr := do
  let lits := (xs.zip vals).filter (·.2 matches .lit _)
  return (← mkLambdaFVars (lits.map (·.1)) b).beta (lits.map (·.2))

/-- Warn like the attribute (`reportLeftovers`) if the check `b` (`shownCheck`) keeps leftovers or
calls functions without a twin that run a compiled recursion. -/
private def warnLeftovers (b : Expr) : MetaM Unit :=
  reportLeftovers "kernel_decide" m!"the check"
    (fun cmd => m!"{cmd} before this declaration generates their twins.") none #[b]

/-- `Eq.refl true`. -/
private def reflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Whether the kernel proves `b = false` by `Eq.refl false`, after `b = true` failed. Nothing is
added to the environment. -/
private def kernelFalse (b : Expr) (lvls : List Name) : MetaM Bool := withoutModifyingEnv do
  let n ← mkAuxDeclName (kind := `_kernel_decide_false)
  let ty ← mkEq b (mkConst ``Bool.false)
  let val := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)
  try
    withOptions (Elab.async.set · false) do
      addDecl <| .thmDecl { name := n, levelParams := lvls, type := ty, value := val }
    return true
  catch _ => return false

/-- The statement and proof of the conversion lemma `∀ ys, b' = true → P'` for the closed
proposition `∀ ys, P'` with `k` binders `ys`, or `none` if `P'` leaves the kernel fragment. -/
private def conversionOf (Q : Expr) (k : Nat) : MetaM (Option (Expr × Expr)) :=
  forallBoundedTelescope Q k fun ys P' => do
    let some (b', back) ← rawHyp? P' | return none
    withLocalDeclD `h (← mkEq b' (mkConst ``Bool.true)) fun h => do
      let ty ← instantiateMVars (← mkForallFVars (ys.push h) P')
      let val ← instantiateMVars (← mkLambdaFVars (ys.push h) (← back h))
      return some (ty, val)

/-- The name of the file-wide conversion lemma with statement `ty`: the structural hash of `ty`
(32 bits) and the hash of its printed form (64 bits). It is derived from the whole statement, not
the goal alone, because the raw Boolean depends on the twins the imports provide, and two modules
that realize the same name must state the same lemma or cannot be imported together.
`realizeConversion` and `sharedLemma?` also compare statements. -/
private def sharedName (ty : Expr) : Name :=
  .str `KernelReduce.KernelDecide s!"conv_{ty.hash}_{(toString ty).hash}"

/-- What `realizeConst` runs, just after the imports, to add the lemma `n` for `Q`: the conversion
again, which must give the statement `ty` that `n` is named after. -/
private def realizeConversion (n : Name) (Q : Expr) (k : Nat) (ty : Expr) : MetaM Unit := do
  let some (ty', val) ← conversionOf Q k
    | throwError "kernel_decide: the conversion of{indentExpr Q}\nfailed where it was realized"
  unless ty' == ty do
    throwError "kernel_decide: the conversion of{indentExpr Q}\ngives, where it is realized,\
      {indentExpr ty'}\ninstead of{indentExpr ty}"
  let lvls := (collectLevelParams (collectLevelParams {} ty) val).params.toList
  addDecl <| .thmDecl { name := n, levelParams := lvls, type := ty, value := val }

/-- Whether the lemma with statement `ty` can be shared over the file: `ty` mentions only imported
constants and no metavariables. The proof is not looked at: `realizeConversion` computes it again
(the local one may cite auxiliary lemmas `simp` added to this module). -/
private def shareable (ty : Expr) : MetaM Bool := do
  if ty.hasMVar then return false
  let env ← getEnv
  return ty.getUsedConstants.all fun c => (env.getModuleIdxFor? c).isSome

/-- The file-wide conversion lemma for `Q` (`k` binders), realized from `kernelDecideAnchor` as
`sharedName ty`. `none` if realizing fails or gives another statement than `ty`. -/
private def sharedLemma? (Q : Expr) (k : Nat) (ty : Expr) : MetaM (Option Expr) := do
  let n := sharedName ty
  try
    realizeConst ``kernelDecideAnchor n (realizeConversion n Q k ty)
    let info ← getConstInfo n
    unless info.type == ty do
      trace[kernel_reduce.kernel_decide] "not shared: `{n}` states{indentExpr info.type}"
      return none
    return some (mkConst n (info.levelParams.map mkLevelParam))
  catch ex =>
    trace[kernel_reduce.kernel_decide] "not shared: realizing `{n}` failed: {ex.toMessageData}"
    return none

/-- The lemma `∀ locals xs, b' = true → P'` for the goal `P`, shared or added by `mkAuxLemma`, with
the arguments to apply it to. Errors if `P` is not decidable or leaves the kernel fragment. -/
private def conversionLemma (P : Expr) : TermElabM (Expr × Array Expr) := do
  let locals ← closureFVars P
  abstractValues P fun xs vals P' => do
    let some inst ← (try some <$> synthInstance (← mkAppM ``Decidable #[P']) catch _ => pure none)
      | throwError "kernel_decide: the proposition{indentExpr P}\nis not decidable: there is no \
          `Decidable` instance for it"
    let some (b', back) ← rawHyp? P' | do
      -- what is left, at the values (as `rawHyp?` converts)
      let (b, _) ← rawifyDecide (mkApp2 (mkConst ``Decidable.decide) P' inst)
      let left ← leftovers (← shownCheck xs vals b)
      let shown := MessageData.joinSep ((left.extract 0 shownLeftovers).toList.map indentD) m!""
      throwError "kernel_decide: the proposition{indentExpr P}\nis outside the kernel fragment: \
        its conversion keeps terms that the kernel evaluates by unfolding instances or \
        `Decidable` values:{shown}\n`decide +kernel` evaluates the `Decidable` instance of the \
        proposition as it is."
    let hyp ← mkEq b' (mkConst ``Bool.true)
    let (ty, val) ← withLocalDeclD `h hyp fun h => do
      let vars := locals ++ xs |>.push h
      return (← mkForallFVars vars P', ← mkLambdaFVars vars (← back h))
    let ty ← instantiateMVars ty
    let val ← instantiateMVars val
    let args := locals ++ vals
    -- once per declaration: when the lemma is new on this environment branch
    let warn (n : Name) (before : Environment) : MetaM Unit := do
      if !before.containsOnBranch n && kernel_reduce.leftovers.get (← getOptions) then
        warnLeftovers (← shownCheck xs vals b')
    if ← shareable ty then
      let Q ← mkForallFVars (locals ++ xs) P'
      let before ← getEnv
      if let some lemma ← sharedLemma? Q (locals.size + xs.size) ty then
        trace[kernel_reduce.kernel_decide] "shared: {ty}"
        warn lemma.constName! before
        return (lemma, args)
    let lvls ← lemmaLevels #[ty, val]
    let before ← getEnv
    let n ← withOptions (Elab.async.set · false) do
      mkAuxLemma (levelParams := lvls) (type := ty) (value := val) (kind? := some `_kernel_decide)
    trace[kernel_reduce.kernel_decide] "{if before.contains n then "reused" else "added"}: {ty}"
    warn n before
    return (mkConst n (lvls.map mkLevelParam), args)

/-- Prove the check `b = true` by `Eq.refl true` in an auxiliary theorem that the kernel checks
now (`decide +kernel`'s `doKernel`), and return it. `P` is the goal, for the errors. -/
private def kernelCheck (P checkTy : Expr) : TermElabM Expr := do
  let b := checkTy.appFn!.appArg!
  if b.hasFVar then
    let xs := (collectFVars {} b).fvarIds
    let names := xs.map fun x => m!"`{mkFVar x}`"
    let which := if xs.size == 1 then m!"variable" else m!"variables"
    throwError "kernel_decide: the check of the proposition{indentExpr P}\ncould not be \
      evaluated: it mentions the local {which} {MessageData.joinSep names.toList m!", "}"
  let lvls ← lemmaLevels #[checkTy]
  try
    let n ← withOptions (Elab.async.set · false) do
      mkAuxLemma (levelParams := lvls) (type := checkTy) (value := reflTrue)
        (kind? := some `_kernel_check)
    return mkConst n (lvls.map mkLevelParam)
  catch ex =>
    if ← kernelFalse b lvls then
      throwError "kernel_decide: the proposition{indentExpr P}\nis false: the kernel evaluated \
        its check to `false`"
    throwError "kernel_decide: the check of the proposition{indentExpr P}\ncould not be \
      evaluated: the kernel did not reduce it to `true` or `false`. The kernel said:\
      {indentD ex.toMessageData}"

/-- Whether `b` is already in kernel spelling, as the checks of a `T.raw` are: no `decide`, `if`,
matcher, `casesOn` or class projection, numerals aside. Syntactic, so that it costs nothing on a
long list literal; erring towards `false` only means that the goal is converted. -/
private def inKernelSpelling (b : Expr) : MetaM Bool := do
  let env ← getEnv
  let b := b.replace natNumeralLit?
  return (b.find? fun
    | .const c _ => c == ``Decidable.decide || c == ``ite || c == ``dite ||
        isCasesOnRecursor env c || isMatcherCore env c ||
        (env.getProjectionFnInfo? c).any (·.fromClass)
    | _ => false).isNone

/-- The elaborator of `kernel_decide`: a goal `b = true` in kernel spelling goes to the kernel as it
is (`kernelCheck`); any other goal through its conversion lemma (`conversionLemma`). -/
@[tactic KernelReduce.kernelDecide] def evalKernelDecide : Tactic := fun _ =>
  closeMainGoalUsing `kernel_decide fun goal _ => do
    -- `let`s out: a list literal of 32 elements or more elaborates to a tree of them
    let P ← zetaReduce (← instantiateMVars goal)
    unless ← isProp P do
      throwError "kernel_decide: the goal{indentExpr P}\nis not a proposition"
    if P.hasMVar then
      throwError "kernel_decide: the goal{indentExpr P}\ncontains metavariables"
    -- a check already in kernel spelling (a hypothesis of `T.raw`) goes to the kernel as it is
    if P.isAppOfArity ``Eq 3 && P.appFn!.appFn!.appArg!.isConstOf ``Bool &&
        P.appArg!.isConstOf ``Bool.true then
      if ← inKernelSpelling P.appFn!.appArg! then
        trace[kernel_reduce.kernel_decide] "direct: {P}"
        return ← kernelCheck P P
    let (lemma, args) ← conversionLemma P
    -- `lemma args : b = true → P'`, `P'` at the arguments being `P` itself
    let .forallE _ checkTy concl _ ← inferType (mkAppN lemma args)
      | throwError "kernel_decide: unexpected type of the conversion lemma"
    unless concl == P do
      throwError "kernel_decide: the conversion lemma at the values does not state the goal\
        {indentExpr concl}"
    let check ← kernelCheck P checkTy
    return mkApp (mkAppN lemma args) check

end KernelReduce

end
