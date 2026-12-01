import KernelReduce

/-!
# Kernel timings of the README's examples

For each example the kernel alone (`Environment.addDeclCore`, no elaborator) checks `e = true` by
`Eq.refl true`, once with the definition as written and once with its twin; each time is the
minimum of 5 runs. Run from the project root, after `lake build`:

    lake env lean bench/Examples.lean

The fold over a list quoted in the README is the row `List.foldl` of `bench/CoreTwins.lean`.
-/

open Lean Meta Elab Term

@[kernel_reduce] def withinTol (x y d : Nat) : Bool :=
  x ≤ y + d && y ≤ x + d

@[kernel_reduce] def allSmall (n : Nat) (f : Nat → Nat) : Bool := decide (∀ i < n, f i ≤ 10)

/-- The time the kernel takes to check `b = true` by `Eq.refl true`: minimum of 5 runs, in µs. -/
def kernelTime (b : Expr) : MetaM Nat := do
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let decl := Declaration.thmDecl
    { name := `examplesBench, levelParams := [], type := ← mkEq b (mkConst ``Bool.true),
      value := refl }
  let env ← getEnv
  let mut best := 1000000000000
  for _ in [0:5] do
    let t0 ← IO.monoNanosNow
    if let .error e := env.toKernelEnv.addDeclCore 0 100000 decl none then
      throwError "the kernel rejected the statement: {e.toMessageData {}}"
    best := min best ((← IO.monoNanosNow) - t0)
  return best / 1000

/-- Prints one row: the term as written, and with its twin. -/
def row (label : String) (written twin : TermElabM Term) : TermElabM Unit := do
  let elabBool (t : TermElabM Term) : TermElabM Expr := do
    let e ← elabTerm (← t) (some (mkConst ``Bool))
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let a ← kernelTime (← elabBool written)
  let b ← kernelTime (← elabBool twin)
  let tenths := (10 * a + b / 2) / b
  IO.println s!"| `{label}` | {a} µs | {b} µs | {tenths / 10}.{tenths % 10} |"

set_option maxHeartbeats 0 in
#eval show TermElabM Unit from do
  IO.println "| example | as written | twin | ratio |\n|---|---:|---:|---:|"
  row "withinTol 1000003 1000000 5"
    `(withinTol 1000003 1000000 5) `(withinTol.raw 1000003 1000000 5)
  row "allSmall 1000 (fun i => i % 7)"
    `(allSmall 1000 (fun i : Nat => i % 7)) `(allSmall.raw 1000 (fun i : Nat => i % 7))
