module

public import KernelReduce.Rawify

/-!
# `@[kernel_reduce]` on a theorem

`mkRawThm` generates `T.raw` from the statement of `T`: each decidable hypothesis in the kernel
fragment becomes a Boolean check `b = true`, the other hypotheses and the conclusion get kernel
spelling, and with `pack` the checks are merged into `T.ok … = true`. The proof of `T.raw` is an
application of `T`, checked once, on variables.
-/

public meta section

open Lean Meta Elab

namespace KernelReduce

/-- Whether `b` contains a `decide`. -/
private def hasDecide (b : Expr) : Bool := (b.find? (·.isConstOf ``Decidable.decide)).isSome

/-- `rawify` on `d := decide P`: the raw Boolean `b` and a proof of `d = b`. A twin unfolded at a
call site can bring in a `decide` the conversion does not reach: then `d` is converted without
unfolding, so that the check calls the twin. -/
def rawifyDecide (d : Expr) : MetaM (Expr × Expr) := do
  let (b, prf) ← rawify d
  if hasDecide b then rawify d (unfold := false) else return (b, prf)

/-- If `P` is decidable and `decide P` lands in the kernel fragment, return the raw Boolean `b`
and a function turning a proof of `b = true` into a proof of `P`. -/
def rawHyp? (P : Expr) : MetaM (Option (Expr × (Expr → MetaM Expr))) := do
  unless ← isProp P do return none
  let some inst ← (try some <$> synthInstance (← mkAppM ``Decidable #[P]) catch _ => pure none)
    | return none
  let (b, prf) ← rawifyDecide (mkApp2 (.const ``Decidable.decide []) P inst)  -- prf : decide P = b
  if hasDecide b then return none
  return some (b, fun h => do mkAppOptM ``of_decide_eq_true #[P, inst, ← mkEqTrans prf h])

/-- For a statement `P` that is not turned into a Boolean check: redirect its constants and unfold
its carrier instances (`g (a + 1) = 2` becomes `g (Nat.add a 1) = 2`). Returns the new statement
and a function turning its proof into one of `P`, or `none` if nothing changes. -/
private def rawProp? (P : Expr) : MetaM (Option (Expr × (Expr → MetaM Expr))) := do
  let (P₁, prf) ← redirect P  -- prf : P = P₁
  let P₂ ← finalPass (← unfoldCarrierProjs P₁)
  if P₂ == P then return none
  return some (P₂, fun h => do mkEqMPR prf (← mkExpectedTypeHint h P₁))

/-- What `mkRawThm` does with one binder. A hypothesis named by `keep` is never `bool`. -/
private inductive HypConv where
  /-- left as it is -/
  | asIs
  /-- a decidable hypothesis, replaced by the Boolean check `b = true` -/
  | bool (b : Expr) (back : Expr → MetaM Expr)
  /-- any other hypothesis whose statement changes, replaced by `P'` -/
  | prop (P' : Expr) (back : Expr → MetaM Expr)

/-- The natural numbers that vanish exactly when the Boolean `b` is `true`, and a function turning
proofs that they are `0` into a proof of `b = true`. -/
private def packTerms (b : Expr) : Array Expr × (Array Expr → Expr) :=
  let sub (x y : Expr) := mkApp2 (mkConst ``Nat.sub) x y
  if b.isAppOfArity ``Nat.ble 2 then
    let x := b.appFn!.appArg!; let y := b.appArg!
    (#[sub x y], fun ps => mkApp3 (mkConst ``ble_of_pack) x y ps[0]!)
  else if b.isAppOfArity ``Nat.beq 2 then
    let x := b.appFn!.appArg!; let y := b.appArg!
    (#[sub x y, sub y x], fun ps => mkApp4 (mkConst ``beq_of_pack) x y ps[0]! ps[1]!)
  else
    let d := mkApp4 (.const ``Bool.rec [1]) (.lam `_ (.const ``Bool []) (mkConst ``Nat) .default)
      (mkRawNatLit 1) (mkRawNatLit 0) b
    (#[d], fun ps => mkApp2 (mkConst ``true_of_pack) b ps[0]!)

/-- The statement and proof of `T.raw` with `pack` (`mkRawThm`). The Boolean checks `bools` of the
binders `xs` of `T` (`conv` says what becomes of each binder) become one hypothesis
`T.ok vars = true`, placed where the last of them was; `T.ok` is added here. `close ys args` gives
the statement and proof of `T.raw` from its binders `ys` and the arguments `args` of `T`. -/
private def packedRaw (declName : Name) (levelParams : List Name) (xs : Array Expr)
    (conv : Array HypConv) (bools : Array Expr)
    (close : Array Expr → Array Expr → MetaM (Expr × Expr)) : MetaM (Expr × Expr) := do
  -- one packed hypothesis `Nat.beq (d₁ + (d₂ + …)) 0 = true`
  let parts := bools.map packTerms
  let ds := parts.flatMap (·.1)
  let sum := ds.pop.foldr (fun d acc => mkApp2 (mkConst ``Nat.add) d acc) ds.back!
  -- A definition, not written out in the statement: the kernel instantiates the statement
  -- of `T.raw` once per argument. It takes the variables the check and their types mention.
  let mut fvars := collectFVars {} sum
  let mut vars := #[]
  for x in xs.reverse do
    if fvars.fvarSet.contains x.fvarId! then
      vars := vars.push x
      fvars := collectFVars fvars (← instantiateMVars (← inferType x))
  vars := vars.reverse
  let rec explicit : Nat → Expr → Expr
    | n + 1, .lam x t b _ => .lam x t (explicit n b) .default
    | _, e => e
  let okVal := explicit vars.size
    (← mkLambdaFVars vars (mkApp2 (mkConst ``Nat.beq) sum (mkRawNatLit 0)))
  let okLvls := levelParams.filter (collectLevelParams {} okVal).params.contains
  addDecl <| .defnDecl
    { name := okName declName, levelParams := okLvls, type := ← inferType okVal
      value := okVal, hints := .abbrev, safety := .safe }
  -- for the kernel only: it is not compiled
  modifyEnv (addNoncomputable · (okName declName))
  let packed ← mkEq (mkAppN (mkConst (okName declName) (okLvls.map mkLevelParam)) vars)
    (mkConst ``Bool.true)
  let last := (conv.zipIdx.filterMap fun | (.bool .., i) => some i | _ => none).back!
  let propDecls ← (xs.zip conv).filterMapM fun (x, c) => do
    let .prop P' _ := c | return none
    return some ((← x.fvarId!.getUserName), P')
  withLocalDeclD `hpack packed fun hp => withLocalDeclsDND propDecls fun hs => do
    -- proofs of `dᵢ = 0`, peeled off `sum = 0`
    let mut zeros := #[]
    let mut rest := sum
    let mut restPf := mkApp3 (mkConst ``Nat.eq_of_beq_eq_true) sum (mkRawNatLit 0) hp
    for d in ds.pop do
      let tail := rest.appArg!
      zeros := zeros.push (mkApp3 (mkConst ``pack_left) d tail restPf)
      restPf := mkApp3 (mkConst ``pack_right) d tail restPf
      rest := tail
    zeros := zeros.push restPf
    let mut ys := #[]
    let mut args := #[]
    let mut j := 0  -- next `prop` hypothesis
    let mut k := 0  -- next Boolean check
    let mut z := 0  -- next `dᵢ = 0` proof
    for (x, c) in xs.zip conv, i in [0:xs.size] do
      match c with
      | .asIs => ys := ys.push x; args := args.push x
      | .prop _ back => ys := ys.push hs[j]!; args := args.push (← back hs[j]!); j := j + 1
      | .bool _ back =>
        let (dsᵢ, mk) := parts[k]!
        args := args.push (← back (mk (zeros.extract z (z + dsᵢ.size))))
        z := z + dsᵢ.size; k := k + 1
        if i == last then ys := ys.push hp
    close ys args

/-- Generate `T.raw` from the statement of `T` (any declaration whose type is a proposition). With
`pack`, the Boolean checks become one hypothesis `T.ok vars = true`, where the last of them was,
with `T.ok vars := Nat.beq (d₁ + (d₂ + …)) 0` (`packedRaw`). The hypotheses named in `keep` are
not turned into checks. Returns the checks, for `reportLeftovers`, as the terms of `T.raw` (of
`T.ok` with `pack`). -/
def mkRawThm (declName : Name) (pack : Bool := false) (keep : Array Ident := #[]) :
    MetaM Generated := do
  let info ← getConstInfo declName
  let lvls := info.levelParams.map mkLevelParam
  let ((type, value), checks) ← forallTelescope info.type fun xs concl => do
    -- the hypotheses to keep as propositions, by binder name
    let mut kept : Array FVarId := #[]
    let shown := privateToUserName declName
    for id in keep do
      let n := id.getId.eraseMacroScopes
      let some x ← xs.findM? fun x => return (← x.fvarId!.getUserName).eraseMacroScopes == n
        | throwErrorAt id "kernel_reduce: `keep {n}`: `{shown}` has no hypothesis named `{n}`"
      unless ← isProp (← inferType x) do
        throwErrorAt id "kernel_reduce: `keep {n}`: `{n}` is not a hypothesis of `{shown}`"
      kept := kept.push x.fvarId!
    -- pass 1: decide which hypotheses to convert
    let mut conv : Array HypConv := #[]
    for h : i in [0:xs.size] do
      let x := xs[i]
      let later := xs[i+1:].toArray.push concl
      let dependedOn ← later.anyM fun y => do
        let t ← instantiateMVars (← if y.isFVar then inferType y else pure y)
        return t.containsFVar x.fvarId!
      let P ← inferType x
      if dependedOn || !(← isProp P) then
        conv := conv.push .asIs
      else if let some (b, back) ←
          (if kept.contains x.fvarId! then pure none else rawHyp? P) then
        conv := conv.push (.bool b back)
      else if let some (P', back) ← rawProp? P then
        conv := conv.push (.prop P' back)
      else
        conv := conv.push .asIs
    -- the statement and proof of `T.raw` from its binders `ys` and the arguments `args` of `T`
    let close (ys args : Array Expr) : MetaM (Expr × Expr) := do
      let (concl₁, prf) ← redirect concl  -- prf : concl = concl₁
      let concl₂ ← finalPass (← unfoldCarrierProjs concl₁)
      let pf ← mkEqMP prf (mkAppN (mkConst declName lvls) args)
      return (← mkForallFVars ys concl₂, ← mkLambdaFVars ys (← mkExpectedTypeHint pf concl₂))
    let bools := conv.filterMap fun | .bool b _ => some b | _ => none
    -- as functions of the variables, so that a warning prints them with their names
    let checks := (if pack && bools.size ≥ 2 then okName declName else rawName declName,
      ← bools.mapM (mkLambdaFVars xs ·))
    let trueE := mkConst ``Bool.true
    if pack && bools.size ≥ 2 then
      return (← packedRaw declName info.levelParams xs conv bools close, checks)
    else
      -- pass 2: introduce the replacement hypotheses
      let decls ← (xs.zip conv).filterMapM fun (x, c) => do
        match c with
        | .asIs => return none
        | .bool b _ => return some ((← x.fvarId!.getUserName), ← mkEq b trueE)
        | .prop P' _ => return some ((← x.fvarId!.getUserName), P')
      withLocalDeclsDND decls fun hs => do
        let mut ys := #[]
        let mut args := #[]
        let mut j := 0
        for (x, c) in xs.zip conv do
          match c with
          | .asIs => ys := ys.push x; args := args.push x
          | .bool _ back | .prop _ back =>
            ys := ys.push hs[j]!; args := args.push (← back hs[j]!); j := j + 1
        return (← close ys args, checks)
  addDecl <| .thmDecl
    { name := rawName declName, levelParams := info.levelParams, type := type, value := value }
  return { twins := #[checks] }

end KernelReduce
