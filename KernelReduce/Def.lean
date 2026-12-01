module

public import KernelReduce.Rawify

/-!
# `@[kernel_reduce]` on a definition

`mkRaw` generates `f.raw`, `f.raw_eq : ∀ xs, f.raw xs = f xs` and `f.raw_def : f.raw = f` by
`rawify`. A recursive definition is first given a form the kernel evaluates step by step,
`f.direct` with `f.direct_eq`: structural recursion (`T.brecOn`) becomes `T.rec` (`mkStructRec`),
well-founded recursion over a `Nat` measure becomes recursion on fuel (`mkFuel?`). Otherwise the
twin is that of the compiled term, and `mkRaw` warns.

The names derive from a base: the definition itself, or `reachBase` for an imported function
reached by `@[kernel_reduce!]`.
-/

public meta section

open Lean Meta Elab

namespace KernelReduce

/-- From `p : ∀ x₁ … xₙ, g x₁ … xₙ = h x₁ … xₙ` build a proof of `g = h`. -/
private def funextN (n : Nat) (p : Expr) : MetaM Expr := do
  match n with
  | 0 => return p
  | n + 1 =>
    let pT ← whnf (← inferType p)
    withLocalDeclD pT.bindingName! pT.bindingDomain! fun x => do
      mkFunExt (← mkLambdaFVars #[x] (← funextN n (mkApp p x)))

/-- `f.direct`, the recursive definition `f` as a recursor application. -/
def directName (n : Name) : Name := n ++ `direct
/-- `f.direct_eq : ∀ xs, f.direct xs = f xs`. -/
def directEqName (n : Name) : Name := n ++ `direct_eq

/-- Add `base.direct := val` and `base.direct_eq : eqType := prf`, with the universe parameters of
`info`. -/
private def addDirect (base : Name) (info : DefinitionVal) (val prf eqType : Expr)
    (hints : ReducibilityHints) : MetaM Unit := do
  addDecl <| .defnDecl
    { name := directName base, levelParams := info.levelParams, type := info.type
      value := val, hints, safety := .safe }
  addDecl <| .thmDecl
    { name := directEqName base, levelParams := info.levelParams, type := eqType, value := prf }

/-- Structural recursion on `t : T` is compiled to `T.brecOn t F`, where `F` receives the results
for *all* subterms. When each case uses only the results for its constructor's recursive fields,
emit `base.direct xs := T.rec (fun fields results => …) … t` and `base.direct_eq` (by induction,
one congruence per result).

The minor premise for `C` is `F (C fields) below`, unfolded and reduced, with `below` built as
`T.brecOn.go` does from pairs `⟨vⱼ, rⱼ⟩`: `vⱼ` the result for a recursive field, `rⱼ` a variable for
what is below it. The case must be free of the `rⱼ`; if a match keeps `below` as an argument (a
second discriminant), the matches are converted first.

`T` must not be mutual, nested, reflexive or indexed. Returns `false` if `f` is not
`T.brecOn t F …`; throws, with the reason, if it is but the direct recursion cannot be built. -/
private def mkStructRec (declName base : Name) (info : DefinitionVal) : MetaM Bool := do
  let lvls := info.levelParams.map mkLevelParam
  let recC := mkConst (directName base) lvls
  let r? ← lambdaTelescope info.value fun xs body => do
    let fn := body.getAppFn
    let args := body.getAppArgs
    let .const (.str T s) (u :: us) := fn | return none
    unless (s == "brecOn" || s.startsWith "brecOn_") && isAuxRecursor (← getEnv) (.str T s) do
      return none
    let some (.inductInfo iv) := (← getEnv).find? T | return none
    let shownT := privateToUserName T
    if iv.all.length != 1 then throwError "`{shownT}` is a mutual inductive type"
    if iv.numNested != 0 then throwError "`{shownT}` is a nested inductive type"
    if iv.numIndices != 0 then throwError "`{shownT}` is an indexed family"
    if iv.isReflexive then throwError "`{shownT}` has a constructor with a field of function type \
      into `{shownT}`"
    let np := iv.numParams
    unless args.size ≥ np + 3 do throwError "`{T}.brecOn` is not fully applied"
    let params := args.extract 0 np
    let motive := args[np]!; let t := args[np + 1]!; let F := args[np + 2]!
    let extra := args.extract (np + 3) args.size
    unless t.isFVar do throwError "the argument of the recursion is not a variable"
    let withMotive (c : Name) := mkApp (mkAppN (.const c (u :: us)) params) motive
    let unfoldF (e : Expr) : MetaM Expr := do
      reduceCore ((← unfoldDefinition? e).getD e).headBeta
    -- the minor premises of `T.brecOn.go`, which build `⟨F (C fields) below, below⟩`
    let goName := .str (.str T "brecOn") "go"
    let some (.defnInfo goInfo) := (← getEnv).find? goName
      | throwError "`{goName}` not found"
    unless goInfo.levelParams.length == us.length + 1 do
      throwError "unexpected universe parameters of `{goName}`"
    let goVal := (goInfo.value.instantiateLevelParams goInfo.levelParams (u :: us)).beta
      (params ++ #[motive, t, F])
    unless goVal.isAppOfArity (mkRecName T) (np + iv.numCtors + 2) do
      throwError "unexpected form of `{goName}`"
    let goMinors := goVal.getAppArgs.extract (np + 1) (np + 1 + iv.numCtors)
    -- Recursive fields are read off the declared constructor type, with the parameters as
    -- variables, as the kernel does: at the actual parameters, in `List (List α)`, `head : List α`
    -- would look recursive.
    let recFieldsOf (ctor : Name) (fields : Array Expr) : MetaM (Array Expr) := do
      let isRec ← forallTelescopeReducing (← getConstInfoCtor ctor).type fun xs _ =>
        (xs.extract np xs.size).mapM fun x => return (← whnf (← inferType x)).getAppFn.isConstOf T
      unless isRec.size == fields.size do
        throwError "unexpected number of fields of `{privateToUserName ctor}`"
      return (fields.zip isRec).filterMap fun (f, r) => if r then some f else none
    let ctorApp (ctor : Name) (fields : Array Expr) := mkAppN (.const ctor us) (params ++ fields)
    -- for each case: if matches were converted, the proof that the result is the reduced case
    let convs ← IO.mkRef (#[] : Array (Option Expr))
    let recFn ← mkRecApp iv (u :: us) params motive fun i ctor fields vs => do
      let recFields ← recFieldsOf ctor fields
      unless recFields.size == vs.size do
        throwError "unexpected minor premise of `{mkRecName T}` for `{ctor}`"
      let below := withMotive (.str T "below")
      withLocalDeclsD (recFields.map fun tl => (`r, fun _ => pure (mkApp below tl))) fun rs => do
        let pairs ← (vs.zip rs).mapM fun (v, r) => mkAppM ``PProd.mk #[v, r]
        let pair := goMinors[i]!.beta (fields ++ pairs)
        unless pair.isAppOfArity ``PProd.mk 4 do throwError "unexpected form of `{goName}`"
        let g₀ ← unfoldF (pair.getArg! 2)  -- `F (C fields) below`
        let deep (g : Expr) : Bool := rs.any (fun r => g.containsFVar r.fvarId!) ||
          (g.find? (·.isConstOf (.str T "below"))).isSome
        let mut g := g₀
        let mut conv := none
        if deep g₀ then
          let r := (← Simp.main g₀ (← Simp.mkContext (config := simpConfig))
            (methods := splitMethods)).1
          if deep r.expr then
            throwError "the case `{privateToUserName ctor}` uses more than the results for its \
              immediate subterms"
          g := r.expr
          conv ← r.proof?.mapM fun p => mkLambdaFVars (fields ++ vs ++ rs) p
        convs.modify (·.push conv)
        return etaCase (← getEnv) g
    let convs ← convs.get
    let recOn (t : Expr) := mkApp recFn t
    let brecOn (t : Expr) := mkApp2 (withMotive fn.constName!) t F
    let go (t : Expr) := mkApp2 (withMotive goName) t F
    let eqTo (t lhs rhs : Expr) := mkApp3 (.const ``Eq [u]) (mkApp motive t).headBeta lhs rhs
    let eqAt (t : Expr) := eqTo t (recOn t) (brecOn t)
    let indMotive ← withLocalDeclD `m (← inferType t) fun m => mkLambdaFVars #[m] (eqAt m)
    let prfFn ← mkRecApp iv (Level.zero :: us) params indMotive fun i ctor fields ihs => do
      let recFields ← recFieldsOf ctor fields
      let c := ctorApp ctor fields
      -- the case, as a function of the results
      let gfn := recFn.getAppArgs[np + 1 + i]!.beta fields
      -- congruence in the results: `gfn (rec tl)… = gfn (brecOn tl)…`
      let mut p ← mkEqRefl gfn
      for ih in ihs, tl in recFields do
        p ← mkCongr p (← mkExpectedTypeHint ih (eqAt tl))
      match convs[i]! with
      | none => mkExpectedTypeHint p (eqAt c)
      | some conv =>
        let brs := recFields.map brecOn
        let mid := gfn.beta brs
        -- the conversion, at the results `brecOn tl` and what is below them
        let e := conv.beta (fields ++ brs ++ recFields.map fun tl => .proj ``PProd 1 (go tl))
        mkEqTrans (← mkExpectedTypeHint p (eqTo c (recOn c) mid))
          (← mkExpectedTypeHint (← mkEqSymm e) (eqTo c mid (brecOn c)))
    let mut prf := mkApp prfFn t
    for e in extra do
      prf ← mkCongrFun prf e
    let α ← inferType body
    let eq := mkApp3 (.const ``Eq [← getLevel α]) α (mkAppN recC xs)
      (mkAppN (mkConst declName lvls) xs)
    return some (← mkLambdaFVars xs (mkAppN (recOn t) extra), ← mkLambdaFVars xs prf,
      ← mkForallFVars xs eq)
  let some (val, prf, eqType) := r? | return false
  addDirect base info val prf eqType info.hints
  return true

/-- Well-founded recursion over a `Nat` measure `μ` is compiled to `WellFounded.Nat.fix μ F`, which
threads proofs (and a packed `PSigma`) through every step. From the unfolding equation
`f xs = rhs[f]` emit instead `base.direct xs := Nat.rec f (fun _ g xs => rhs[g]) (μ xs + 1) xs`
and `base.direct_eq`. The base case is `f` itself, so the equation holds for any fuel and no bound
has to be proved; `μ xs + 1` is enough that the base case is never evaluated. Returns `false` if
the shape does not apply. -/
private def mkFuel? (declName base : Name) (info : DefinitionVal) : MetaM Bool := do
  let lvls := info.levelParams.map mkLevelParam
  let fC := mkConst declName lvls
  let directC := mkConst (directName base) lvls
  let T := info.type
  let u ← getLevel T
  let some eqnName ← getUnfoldEqnFor? declName (nonRec := false) | return false
  -- `def f (l : List Nat) : Nat := …` with `termination_by l.length` is compiled to `fix μ F`,
  -- without a binder for `l`
  let value ← lambdaTelescope info.value fun xs body => do
    if body.isAppOfArity ``WellFounded.Nat.fix 4 then
      withLocalDeclD `x (body.getArg! 0) fun x => mkLambdaFVars (xs.push x) (mkApp body x)
    else pure info.value
  let r? ← lambdaTelescope value fun xs body => do
    -- locate the measure: `f xs` is `fix μ F packed`, possibly through `f._unary`
    let mut call := body
    if let .const c _ := call.getAppFn then
      if declName.isPrefixOf c && c != declName then
        if let some (.defnInfo aux) := (← getEnv).find? c then
          call := (aux.value.instantiateLevelParams aux.levelParams call.getAppFn.constLevels!).beta
            call.getAppArgs
    unless call.getAppFn.isConstOf ``WellFounded.Nat.fix && call.getAppNumArgs == 5 do return none
    let μ := call.getAppArgs[2]!; let packed := call.getAppArgs[4]!
    let fuel := mkApp (mkConst ``Nat.succ) (← reduceCore (mkApp μ packed).headBeta)
    -- the unfolding equation, at `xs`
    let eqn := mkAppN (mkConst eqnName lvls) xs
    let some (_, _, rhs) := (← instantiateMVars (← inferType eqn)).eq? | return none
    let absF (g : Expr) (e : Expr) := e.replace fun t => if t == fC then some g else none
    let motive := Expr.lam `_ (mkConst ``Nat) T .default
    let stepFn ← withLocalDeclD `g T fun g => do  -- fun g xs => rhs[g]
      mkLambdaFVars (#[g] ++ xs) (absF g rhs)
    let b := Expr.lam `_ (mkConst ``Nat) stepFn .default
    let recOn (t : Expr) := mkApp4 (.const ``Nat.rec [u]) motive fC b t
    let eqAt (t : Expr) := mkApp3 (.const ``Eq [u]) T (recOn t) fC
    let indMotive ← withLocalDeclD `m (mkConst ``Nat) fun m => mkLambdaFVars #[m] (eqAt m)
    let base ← mkExpectedTypeHint (← mkEqRefl fC) (eqAt (mkConst ``Nat.zero))
    -- `(fun xs => rhs[f]) = f`, from the unfolding equation
    let unfoldFn ← funextN xs.size (← mkLambdaFVars xs (← mkEqSymm eqn))
    let step ← withLocalDeclD `k (mkConst ``Nat) fun k =>
      withLocalDeclD `ih (eqAt k) fun ih => do
        let p ← mkCongrArg stepFn ih  -- stepFn (rec k) = stepFn f
        let q ← mkEqTrans p (← mkExpectedTypeHint unfoldFn (← mkEq (mkApp stepFn fC) fC))
        mkLambdaFVars #[k, ih] (← mkExpectedTypeHint q (eqAt (mkApp (mkConst ``Nat.succ) k)))
    let mut prf := mkApp4 (.const ``Nat.rec [0]) indMotive base step fuel
    for x in xs do
      prf ← mkCongrFun prf x
    let α ← inferType body
    let eq := mkApp3 (.const ``Eq [← getLevel α]) α (mkAppN directC xs) (mkAppN fC xs)
    return some (← mkLambdaFVars xs (mkAppN (recOn fuel) xs), ← mkLambdaFVars xs prf,
      ← mkForallFVars xs eq)
  let some (val, prf, eqType) := r? | return false
  addDirect base info val prf eqType .abbrev
  return true

/-- Generate `base.raw`, `base.raw_eq : ∀ xs, base.raw xs = declName xs` and
`base.raw_def : base.raw = declName`, unless they exist. `root` is the tagged or reached
definition, `declName` is `root` or an auxiliary under its name (`root.go`, `root._f`,
`root._unary`; these get their twins first), and `base` is `declName` with the prefix `root`
replaced by `rootBase` (`root`, or `reachBase`).

Returns the twins to search for leftovers and, for a twin of a compiled recursion, why it is one.
Such a twin keeps `brecOn` or `WellFounded.fix` by design, so it and its auxiliaries are not
searched (`quiet`). -/
partial def mkRaw (root declName : Name) (rootBase : Name := root) (quiet : Bool := false) :
    MetaM Generated := do
  let base := declName.replacePrefix root rootBase
  if (← twinBase? declName) == some base then return {}
  if (← getEnv).contains (rawName base) then
    -- `base.raw` exists and is not a twin (no `base.raw_def`). For an auxiliary it is left alone;
    -- for the declaration itself, doing nothing would look like success.
    if declName == root then
      throwError "kernel_reduce: `{privateToUserName (rawName base)}` already exists and is not a \
        twin of `{privateToUserName declName}` (there is no \
        `{privateToUserName (rawDefName base)}`): the twin would take that name"
    return {}
  let info ← getConstInfoDefn declName
  let lvls := info.levelParams.map mkLevelParam
  -- recursive definitions: start from the direct recursion if there is one
  let env ← getEnv
  let mut why : Option MessageData := none
  let mut whyFuel : Option MessageData := none
  let mut viaDirect ← try mkStructRec declName base info catch ex =>
    setEnv env; why := some ex.toMessageData; pure false
  unless viaDirect do
    viaDirect ← try mkFuel? declName base info catch ex =>
      setEnv env; whyFuel := some ex.toMessageData; pure false
  if why.isNone && info.all.length > 1 then
    why := some m!"it is defined by mutual recursion"
  let mut quiet := quiet
  let mut out : Generated := {}
  unless viaDirect do
    -- the twin of the compiled recursion is correct but slow: say so (for `f._unary`, show `f`)
    let shown := privateToUserName (if declName.isInternalDetail then root else declName)
    let forShown := if shown == privateToUserName root then m!"" else m!" for `{shown}`"
    let uses (p : Name → Bool) : Bool := info.value.getUsedConstants.any p
    -- only the warning is optional: `@[kernel_reduce!]` decides on `fallbacks`
    let warn (msg : MessageData) : MetaM Unit := do
      if kernel_reduce.leftovers.get (← getOptions) then
        logWarning m!"{msg}\n(`set_option kernel_reduce.leftovers false` turns this warning off)"
    if uses (isBRecOnRecursor env) then
      warn m!"kernel_reduce: no direct recursion for `{shown}`\
        {match why with | some w => m!" ({w})" | none => m!""}; `{rawName shown}` is the twin \
        of the compiled `brecOn` term, which carries the results for all subterms and is slow in \
        the kernel"
      out := { out with fallbacks := out.fallbacks.push m!"no direct recursion{forShown}\
        {match why with | some w => m!": {w}" | none => m!""}" }
      quiet := true
    else if uses (`WellFounded).isPrefixOf then
      -- `mkFuel?` returns `false` when the measure is not a `Nat`, and throws on anything else
      let reason := whyFuel.getD m!"its termination measure is not a `Nat`"
      warn m!"kernel_reduce: no fuel recursion for `{shown}` ({reason}); \
        `{rawName shown}` is the twin of the compiled `WellFounded.fix` term, which the kernel \
        may not be able to evaluate"
      out := { out with fallbacks := out.fallbacks.push m!"no fuel recursion{forShown}: {reason}" }
      quiet := true
  let src ← if viaDirect then pure (← getConstInfoDefn (directName base)).value
    else pure info.value
  -- twins for the recursion compiler's auxiliaries (`f._f`, `f._unary`, …) come first
  for c in src.getUsedConstants do
    if c != declName && root.isPrefixOf c && !(← isMatcher c) then
      if let some (.defnInfo _) := (← getEnv).find? c then
        let g ← mkRaw root c rootBase quiet
        out := { twins := out.twins ++ g.twins, fallbacks := out.fallbacks ++ g.fallbacks }
  let rawC := mkConst (rawName base) lvls
  let (rawVal, prfVal, eqType, arity) ← lambdaTelescope src fun xs body => do
    let (raw, prf) ← rawify body  -- prf : body = raw
    let α ← inferType body
    let orig := mkAppN (mkConst declName lvls) xs
    let mut back ← mkEqSymm prf  -- raw = body
    if viaDirect then
      let viaRec := mkAppN (mkConst (directName base) lvls) xs
      back ← mkEqTrans (← mkExpectedTypeHint back (← mkEq raw viaRec))
        (mkAppN (mkConst (directEqName base) lvls) xs)
    let eq := mkApp3 (.const ``Eq [← getLevel α]) α (mkAppN rawC xs) orig
    return (← mkLambdaFVars xs raw, ← mkLambdaFVars xs back, ← mkForallFVars xs eq, xs.size)
  addDecl <| .defnDecl
    { name := rawName base, levelParams := info.levelParams, type := info.type
      value := rawVal, hints := info.hints, safety := .safe }
  -- The twin is not compiled. Compiled code that mentions it runs the function, which is equal
  -- to it (`raw_def`); if the function is not computable, neither is the twin.
  if Lean.isNoncomputable (← getEnv) declName then
    modifyEnv (addNoncomputable · (rawName base))
  else
    match Compiler.setImplementedBy (← getEnv) (rawName base) declName with
    | .ok env => setEnv env
    | .error _ => modifyEnv (addNoncomputable · (rawName base))
  -- the kernel checks once, on variables, that `prfVal` has this type
  addDecl <| .thmDecl
    { name := rawEqName base, levelParams := info.levelParams, type := eqType, value := prfVal }
  let defType := mkApp3 (.const ``Eq [← getLevel info.type]) info.type rawC (mkConst declName lvls)
  addDecl <| .thmDecl
    { name := rawDefName base, levelParams := info.levelParams, type := defType
      value := ← funextN arity (mkConst (rawEqName base) lvls) }
  unless quiet do out := { out with twins := out.twins.push (rawName base, #[rawVal]) }
  return out

end KernelReduce
