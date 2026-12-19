import Lean.Replay
import Lean.Util.Path

/-!
Run with `lake env lean --run ReplayProofs.lean` after `lake build`.
The verifier imports only the external dependencies. It reads each local
module as data and submits the declarations to the kernel a second time.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut todo : List Name := [`RankDifferences]
  let mut visited : NameSet := {}
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut numModules := 0
  let mut compilerAux := 0
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if visited.contains m then continue
    visited := visited.insert m
    if [`Mathlib, `Init, `Std, `Lean].contains m.getRoot then
      deps := deps.push {module := m}
      continue
    let (data, _) ← readModuleData (← findOLean m)
    numModules := numModules + 1
    for dep in data.imports do todo := dep.module :: todo
    for ci in data.constants do
      -- Only skip the compiler's executable copies of recursive definitions.
      -- The logical definitions themselves are included in the replay.
      if (ci.isPartial || ci.isUnsafe) && (ci.name matches .str _ "_unsafe_rec") then
        compilerAux := compilerAux + 1
        continue
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Unexpected unsafe or partial declaration {ci.name}"
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"Unexpected project axiom {ci.name}"
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"Unproved obligation in {ci.name}"
      decls := decls.insert ci.name ci
  -- Lean's declaration index normalizes private names during replay.
  let mut names : NameSet := {}
  for (n, _) in decls do
    let userName := privateToUserName n
    if names.contains userName then
      throw <| IO.userError s!"Duplicate normalized name {userName}"
    names := names.insert userName
  let base ← importModules deps {} (trustLevel := 0)
  let checked ← base.replay decls
  for (n, _) in decls do
    unless checked.contains n do throw <| IO.userError s!"Missing declaration {n}"
  for entry in [`Differential.Ordinary.difference_bound, `Differential.Ordinary.rank_gap_limit,
      `Differential.Ordinary.positive_rth, `Differential.infinitely_many_drops,
      `Differential.all_higher_orders_one, `Differential.all_higher_orders_two] do
    unless decls.contains entry && checked.contains entry do
      throw <| IO.userError s!"Missing theorem {entry}"
  IO.println s!"Omitted {compilerAux} compiler-generated executable recursion helpers."
  IO.println s!"Kernel replay passed for {decls.size} declarations from {numModules} project modules."
