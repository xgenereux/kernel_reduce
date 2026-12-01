module

public import KernelReduce.Def
public import KernelReduce.Thm

/-!
# The attribute `@[kernel_reduce]`

`addTwin` dispatches to `mkRaw` or `mkRawThm`. `@[kernel_reduce!]` also generates the twins of the
functions the twin calls that have none (`generateReaching`, `reach`).
-/

public section

-- An attribute is looked up by the last component of its syntax kind, so the kind can be
-- `KernelReduce.kernel_reduce`, which leaves the root name `kernel_reduce` free. The `&` keeps
-- `kernel_reduce`, `pack` and `keep` from becoming reserved words (a leading atom is not reserved
-- implicitly when it is one of two alternatives).
/-- `@[kernel_reduce]` generates the kernel-friendly twin of a declaration written in ordinary
notation.

* On a definition `f`: `f.raw`, with `f.raw_eq : ∀ xs, f.raw xs = f xs` and
  `f.raw_def : f.raw = f`.
* On a theorem `T`: `T.raw`, whose decidable hypotheses in the kernel fragment are Boolean checks
  `… = true`, proved by `Eq.refl true`. `pack` merges them into one, `T.ok … = true`;
  `keep h₁ h₂ …` leaves the named hypotheses as propositions.

`@[kernel_reduce!]` (also with `pack` and `keep`) first generates the twins of the functions the
twin (on a theorem, its Boolean checks) calls that have none and run a compiled recursion, and so
on down: `g.raw` for a function of the current module, `KernelReduce.Reach.<current module>.g.raw`
for an imported one.

See `README.md` and `docs/Reference.md`. -/
syntax (name := KernelReduce.kernel_reduce) ("kernel_reduce!" <|> &"kernel_reduce") (&" pack")?
  (&" keep" (ppSpace ident)+)? : attr

end

public meta section

open Lean Meta Elab

namespace KernelReduce

/-! ### `@[kernel_reduce!]`: twins for the functions a twin calls -/

/-- The state of one application of `@[kernel_reduce!]`, which survives the rollbacks of the
environment (the twins themselves are in the environment). -/
private structure ReachState where
  /-- the functions whose twins are being generated: a guard against cycles -/
  inProgress : NameSet := {}
  /-- the functions that could not be given a twin, with the reason; not tried again -/
  failed : NameMap MessageData := {}
  /-- the functions without a twin that the twins kept for reached functions call -/
  unresolved : Array Name := #[]

/-- The monad of `@[kernel_reduce!]`. -/
private abbrev ReachM := StateRefT ReachState MetaM

/-- `set_option trace.kernel_reduce.reach true` shows what `@[kernel_reduce!]` tries, keeps and
discards. -/
initialize registerTraceClass `kernel_reduce.reach

/-- Undo what was generated since `s`: environment, messages, and the caches that could hold the
value of a constant that will be generated again, differently. -/
private def rollback (s : Meta.SavedState) : MetaM Unit := do
  s.restore
  -- `modifyEnv` empties the caches of `CoreM` and `MetaM`; `restore` does not
  modifyEnv id

/-- What keeps the body of a constant from being converted (`noBody?`). -/
private inductive NoBody where
  /-- a definition of an imported `module` that does not expose its body: an axiom here, in the
  private scope too -/
  | notExposedToModule
  /-- an `opaque` or `partial` definition -/
  | opaqueOrPartial
  /-- not a definition -/
  | notDefinition
  /-- an `unsafe` definition -/
  | unsafeDef
  /-- a definition whose body the exporting scope asked for does not see -/
  | notExposed

/-- Why the body of `c` cannot be converted, if it cannot: `c` must be a safe definition whose
body this module sees, and whose body is visible in the scope given by `isExporting`. -/
private def noBody? (c : Name) (isExporting : Bool) : MetaM (Option NoBody) := do
  -- in the public scope of a `module` an unexposed definition looks like an axiom
  match ← withoutExporting (getConstInfo c) with
  | .defnInfo defn =>
    unless defn.safety == .safe do return some .unsafeDef
    let .defnInfo _ ← withExporting (isExporting := isExporting) (getConstInfo c)
      | return some .notExposed
    return none
  | .opaqueInfo _ => return some .opaqueOrPartial
  | _ =>
    return some (if wasOriginallyDefn (← getEnv) c then .notExposedToModule else .notDefinition)

/-- Why `@[kernel_reduce!]` cannot give `c` a twin, if it cannot (`noBody?`, its body seen from
the public scope unless `c` is private). (`evaluatedDefs` already excludes constructors,
instances, matchers, `opaque` definitions and the like.) -/
private def unreachable? (c : Name) : MetaM (Option MessageData) := do
  return (← noBody? c (isExporting := !isPrivateName c)).map fun
    | .notExposedToModule => m!"its body is not exposed to this module"
    | .opaqueOrPartial | .notDefinition => m!"it is not a definition"
    | .unsafeDef => m!"it is `unsafe`"
    | .notExposed => m!"its body is not exposed"

mutual

/-- Generate a twin for `root` by `gen`; if it calls `untwinnedCallees`, roll back, `reach` them,
and generate again, until no new callee can be reached. With `stopOnFallback`, a twin of a
compiled recursion is returned at once, for the caller to discard. -/
private partial def generateReaching (root : Name) (stopOnFallback : Bool) (gen : MetaM Generated) :
    ReachM Generated := do
  let s ← (saveState : MetaM _)
  let g ← gen
  if stopOnFallback && !g.fallbacks.isEmpty then return g
  let callees ← untwinnedCallees (some root) (g.twins.flatMap (·.2))
  let st ← get
  let new := callees.filter fun c => !st.failed.contains c && !st.inProgress.contains c
  if new.isEmpty then return g
  rollback s
  for c in new do
    reach c
    -- each round gives every new callee a twin or a reason, so the rounds end
    if (← twinBase? c).isNone && !(← get).failed.contains c then
      modify fun st => { st with failed := st.failed.insert c m!"not reached" }
  generateReaching root stopOnFallback gen

/-- Give `c`, which a twin calls, a twin of its own (under `reachBase` if `c` is imported). It is
kept if `c` is not recursive or its recursion becomes direct or fuel; otherwise, or if generating
it throws, everything is rolled back and `c` is recorded as failed, with the reason. -/
private partial def reach (c : Name) : ReachM Unit := do
  if (← twinBase? c).isSome || (← get).failed.contains c then return
  if (← get).inProgress.contains c then
    trace[kernel_reduce.reach] "`{c}`: already being reached"
    return
  let fail (why : MessageData) : ReachM Unit := do
    trace[kernel_reduce.reach] "`{c}`: no twin ({why})"
    modify fun st => { st with failed := st.failed.insert c why }
  if let some why ← unreachable? c then
    fail why
    return
  trace[kernel_reduce.reach] "`{c}`: reaching"
  modify fun st => { st with inProgress := st.inProgress.insert c }
  let env ← getEnv
  let rootBase := if (env.getModuleIdxFor? c).isSome then reachBase env.mainModule c else c
  let s ← (saveState : MetaM _)
  -- Public unless `c` is private, whichever declaration reaches it first: a later public
  -- declaration may call it. Running out of heartbeats or recursion depth is caught too.
  tryCatchRuntimeEx (do
    let g ← withExporting (isExporting := !isPrivateName c) <|
      generateReaching c true (mkRaw c c rootBase)
    if let some why := g.fallbacks[0]? then
      rollback s
      fail why
    else
      trace[kernel_reduce.reach] "`{c}`: twin kept"
      for d in ← untwinnedCallees (some c) (g.twins.flatMap (·.2)) do
        unless (← get).unresolved.contains d do
          modify fun st => { st with unresolved := st.unresolved.push d })
    fun ex => do
      rollback s
      fail m!"generating its twin failed: {ex.toMessageData}"
  modify fun st => { st with inProgress := st.inProgress.erase c }

end

/-! ### The attribute -/

/-- `reportLeftovers` for the twin `twin` of `root`, generated by the attribute. -/
private def reportTwin (root twin : Name) (es : Array Expr)
    (reach? : Option (NameMap MessageData × Array Name) := none) : MetaM Unit :=
  reportLeftovers "kernel_reduce" m!"`{privateToUserName twin}`"
    (fun cmd => m!"`@[kernel_reduce!]` on this declaration generates their twins; so does {cmd} \
      before it.") (some root) es reach?

/-- The arguments of one application of the attribute,
`kernel_reduce(!)? (pack)? (keep ident+)?`. -/
structure AttrArgs where
  /-- `kernel_reduce!`: first generate the twins of the functions the twin calls -/
  bang : Bool := false
  /-- `pack`: merge the Boolean checks of a theorem into one -/
  pack : Bool := false
  /-- `keep h₁ h₂ …`: the hypotheses of a theorem that stay propositions; an error about one of
  them points at its name -/
  keep : Array Ident := #[]

/-- Parse the syntax of the attribute (see the `syntax` declaration above). -/
private def parseAttrArgs (stx : Syntax) : CoreM AttrArgs := do
  let mk (bang : Bool) (pack : Option Syntax) (keep : Option (Array Ident)) : AttrArgs :=
    { bang, pack := pack.isSome, keep := keep.getD #[] }
  match stx with
  | `(attr| kernel_reduce $[pack%$p]? $[keep $ks*]?) => return mk false p ks
  | `(attr| kernel_reduce! $[pack%$p]? $[keep $ks*]?) => return mk true p ks
  | _ => throwError "kernel_reduce: expected `@[kernel_reduce]` or `@[kernel_reduce!]`, optionally \
      with `pack` and/or `keep h₁ h₂ …`"

/-- What `@[kernel_reduce]` does with `declName`: `mkRawThm` if its type is a proposition, else
`mkRaw`; with `bang`, through `generateReaching`. -/
def addTwin (declName : Name) (args : AttrArgs) : MetaM Unit := do
  let { bang, pack, keep } := args
  let info ← withoutExporting (getConstInfo declName)
  let shown := privateToUserName declName
  let gen : MetaM Generated ← do
    if ← isProp info.type then
      pure (mkRawThm declName pack keep)
    else
      if pack || !keep.isEmpty then
        throwError "kernel_reduce: `pack` and `keep` are for theorems, and `{shown}` is not one"
      -- the body as the current scope sees it
      match ← noBody? declName (← getEnv).isExporting with
      | none => pure (mkRaw declName declName)
      | some .unsafeDef => throwError "kernel_reduce: `{shown}` is `unsafe`"
      | some .notExposed =>
        throwError "kernel_reduce: the body of `{shown}` is not exposed. Its twin unfolds it, and \
          so does the kernel wherever the twin is evaluated: mark `{shown}` with `@[expose]`"
      | some .opaqueOrPartial =>
        throwError "kernel_reduce: `{shown}` is `opaque` or `partial`: it has no body for the \
          kernel to unfold"
      | some .notExposedToModule =>
        throwError "kernel_reduce: the body of `{shown}` is not exposed to this module. Its twin \
          unfolds it, and so does the kernel wherever the twin is evaluated: `{shown}` needs \
          `@[expose]` where it is defined"
      | some .notDefinition =>
        throwError "kernel_reduce: `{shown}` is neither a definition nor a theorem"
  unless bang do
    for (twin, es) in (← gen).twins do
      reportTwin declName twin es
    return
  -- The kernel must check each declaration before `generateReaching` decides to keep it: with
  -- `Elab.async`, a rejection would be reported later, after the rollback or for a kept twin.
  withOptions (Elab.async.set · false) do
    let (g, st) ← (generateReaching declName false gen).run {}
    for (twin, es) in g.twins, i in [0:g.twins.size] do
      reportTwin declName twin es
        (some (st.failed, if i + 1 == g.twins.size then st.unresolved else #[]))

initialize registerBuiltinAttribute {
  name := `kernel_reduce
  descr := "generate the kernel-friendly twin of a definition (`f.raw`, with \
    `f.raw_eq : f.raw xs = f xs`) or of a theorem (`T.raw`, whose decidable hypotheses are Boolean \
    checks; `pack`: one packed check; `keep h₁ h₂ …`: these hypotheses stay propositions); \
    `kernel_reduce!` also generates the twins of the functions it calls that have none"
  applicationTime := .afterCompilation
  add := fun declName stx kind => do
    unless kind == .global do
      throwError "kernel_reduce: the attribute cannot be `local` or `scoped`"
    let args ← parseAttrArgs stx
    discard <| (addTwin declName args).run {} {}
}

end KernelReduce

end
