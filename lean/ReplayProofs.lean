import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.Path

/-!
# Replay the three papers with the Lean kernel

Run `lake env lean --run ReplayProofs.lean` from this directory after
`lake build`. No local proof module is imported into the starting
environment. The only non-proof sources here are this verifier and
the separate report of theorem statements and axioms in Audit.lean.
-/
open Lean

private def sameDeclaration (a b : ConstantInfo) : Bool :=
  a.name == b.name && Expr.equal a.type b.type && a.levelParams == b.levelParams &&
    match a.value? true, b.value? true with
    | some x, some y => Expr.equal x y
    | none, none => true
    | _, _ => false

private def externalModule (m : Name) : Bool :=
  [`Mathlib, `Init, `Std, `Lean].contains m.getRoot

private def sources : IO NameSet := do
  let mut names : NameSet := {}
  for item in ← (System.FilePath.mk ".").readDir do
    let file := item.fileName
    if file.endsWith ".lean" && file != "Audit.lean" && file != "ReplayProofs.lean" then
      names := names.insert (Name.mkSimple (file.dropRight 5))
  return names

private def required : List Name := [
  `Differential.Ordinary.difference_bound,
  `Differential.Ordinary.rank_gap_limit,
  `Differential.Ordinary.positive_rth,
  `Differential.infinitely_many_drops,
  `Differential.all_higher_orders_one,
  `Differential.all_higher_orders_two,
  `Critical.Paper.eq1,
  `Critical.Paper.boundary_direct,
  `Critical.Paper.eq4,
  `Critical.Paper.weighted,
  `Critical.Paper.tower,
  `Critical.Local.lift_at_prime,
  `Critical.Standard.faithful,
  `Critical.Standard.critical_group,
  `Critical.Standard.invariant_factors,
  `Critical.Standard.induced_permutation,
  `Critical.Standard.reported_discrepancy,
  `Critical.DualTower.boundary,
  `Critical.Young.polynomial_smith_iff,
  `Critical.DualTower.classification,
  `Critical.DualTower.restricted_larger,
  `TorsionRealization.realization_iff,
  `TorsionRealization.Paper.literal_iff,
  `TorsionRealization.Paper.displayed_modulus,
  `TorsionRealization.simultaneous_modulus,
  `TorsionRealization.simultaneous_marked,
  `TorsionRealization.up_torsion_iff,
  `TorsionRealization.gram_torsion_iff,
  `TorsionRealization.Design.all_large_copies,
  `TorsionRealization.Design.six_all_large,
  `TorsionRealization.Design.Cover.paper_x,
  `TorsionRealization.Eight.Chen.common_template,
  `TorsionRealization.TwelveBinary.second_plane_exact,
  `TorsionRealization.TwelveTernary.realize,
  `TorsionRealization.Direct.direct_critical,
  `TorsionRealization.Direct.actual_family,
  `TorsionRealization.Table64.five_examples,
  `TorsionRealization.Compression.Forest.reduced,
  `TorsionRealization.binary_torsion_iff,
  `TorsionRealization.small_groups_iff,
  `TorsionRealization.small_marked_iff,
  `TorsionRealization.least_torsion_parameter,
  `TorsionRealization.least_odd_torsion_parameter]

/-- Make the two alternative arguments auditable. These checks look
through proof terms, even if both routes live in the same import graph. -/
private def checkRoute (env : Environment) (root : Name)
    (inside outside : List Name) : IO NameSet := do
  let (_, st) := ((CollectAxioms.collect root).run env).run {}
  for n in inside do
    unless st.visited.contains n do
      throw <| IO.userError s!"Expected proof of {root} to use {n}"
  for n in outside do
    if st.visited.contains n then
      throw <| IO.userError s!"Unexpected dependency of {root} on {n}"

  return st.visited

/-- Replay §9 once more directly over external imports. Only its own
    dependencies are available in this second kernel environment. -/
private def isolateTower (base : Environment) (visited : NameSet)
    (declarations : Std.HashMap Name ConstantInfo) (owners : Std.HashMap Name Name) : IO Nat := do
  let mut terms : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in declarations do
    if visited.contains n then
      let m := owners[n]!
      if [`TowerUyarTableaux, `TowerUyarWreath, `TowerLabels, `TowerShapes].contains m ||
          (m == `TowerUyarColors && n != `Critical.Gaetz.permIncl_range) then
        throw <| IO.userError s!"Unexpected dependency in the isolated proof: {n} from {m}"
      terms := terms.insert n ci
  unless terms.contains `Critical.Paper.tower do
    throw <| IO.userError "The isolated proof is missing its conclusion"
  let isolated ← base.replay terms
  for (n, ci) in terms do
    let some actual := isolated.checked.get.find? n
      | throw <| IO.userError s!"Missing declaration in the isolated proof: {n}"
    unless sameDeclaration ci actual do
      throw <| IO.userError s!"Changed declaration in the isolated proof: {n}"
  return terms.size

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let localSources ← sources
  let mut todo : List Name := [`RankDifferences, `CriticalGroups, `TorsionRealization]
  let mut visited : NameSet := {}
  let mut deps : Array Import := #[]
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut owners : Std.HashMap Name Name := {}
  let mut normalized : Std.HashMap Name Name := {}
  let mut helpers : NameSet := {}
  let mut duplicates : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  let mut theorems := 0
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if visited.contains m then continue
    visited := visited.insert m
    if externalModule m then
      deps := deps.push {module := m}
      continue
    unless localSources.contains m do
      throw <| IO.userError s!"Missing local source for {m}"
    let path ← IO.FS.realPath (← findOLean m)
    let expected ← IO.FS.realPath (System.FilePath.mk ".lake/build/lib/lean" / s!"{m}.olean")
    unless path == expected do
      throw <| IO.userError s!"Unexpected build path for {m}: {path}"
    let (data, _) ← readModuleData path
    modules := modules + 1
    for dep in data.imports do todo := dep.module :: todo
    for ci in data.constants do
      if ci.isPartial || ci.isUnsafe then
        unless ci.name matches .str _ "_unsafe_rec" do
          throw <| IO.userError s!"Unexpected unsafe or partial declaration {ci.name} in {m}"
        helpers := helpers.insert ci.name
        continue
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"Unexpected project axiom {ci.name}"
      -- Equation lemmas can be generated in more than one importing module.
      if let some old := declarations[ci.name]? then
        let .thmInfo theoremInfo := ci
          | throw <| IO.userError s!"Repeated non-theorem {ci.name}"
        unless (old matches .thmInfo _) && sameDeclaration old ci do
          throw <| IO.userError s!"Conflicting declarations named {ci.name}"
        let fresh := Name.num `RepeatedEquation duplicates.size
        duplicates := duplicates.insert fresh
          (.thmInfo {theoremInfo with name := fresh, all := [fresh]})
        continue
      let userName := privateToUserName ci.name
      if let some old := normalized[userName]? then
        throw <| IO.userError s!"Duplicate normalized name {userName} in {old} and {m}"
      normalized := normalized.insert userName m
      owners := owners.insert ci.name m
      declarations := declarations.insert ci.name ci
      if ci matches .thmInfo _ then theorems := theorems + 1
  for m in localSources do
    unless visited.contains m && !externalModule m do
      throw <| IO.userError s!"Source outside the proof roots {m}"
  for n in helpers do
    unless declarations.contains n.getPrefix do
      throw <| IO.userError s!"No logical definition corresponding to {n}"
  for (n, ci) in declarations do
    for used in ci.getUsedConstantsAsSet do
      if helpers.contains used || used == `sorryAx then
        throw <| IO.userError s!"Forbidden dependency of {n} on {used}"
  for n in required do
    unless declarations[n]? matches some (.thmInfo _) do
      throw <| IO.userError s!"Missing theorem {n}"
  let mut selected : NameSet := {}
  for line in ← IO.FS.lines "Audit.lean" do
    if line.startsWith "#check " then
      let n := (line.drop 7).trim.toName
      unless declarations[n]? matches some (.thmInfo _) do
        throw <| IO.userError s!"Audited name is not a project theorem: {n}"
      if selected.contains n then throw <| IO.userError s!"Repeated audit entry: {n}"
      selected := selected.insert n
  unless selected.size > 0 do throw <| IO.userError "Missing audited theorems"
  let base ← importModules deps {} (trustLevel := 0)
  for (n, _) in declarations do
    if (base.checked.get.find? n).isSome then
      throw <| IO.userError s!"Declaration already present in external imports {n}"
  let checked ← base.replay declarations
  let mut names := #[]
  for (n, ci) in declarations do
    let some result := checked.checked.get.find? n
      | throw <| IO.userError s!"Missing kernel declaration {n}"
    unless sameDeclaration ci result do
      throw <| IO.userError s!"Changed type or value for {n}"
    names := names.push n
  -- The distinct terms above already determine the axiom closure. Submit
  -- each repeated occurrence again under a fresh name in a separate check.
  for (n, _) in duplicates do
    if (checked.checked.get.find? n).isSome then
      throw <| IO.userError s!"Unexpected collision for a repeated theorem: {n}"
  let again ← checked.replay duplicates
  for (n, ci) in duplicates do
    let some result := again.checked.get.find? n
      | throw <| IO.userError s!"Missing repeated theorem: {n}"
    unless sameDeclaration ci result do
      throw <| IO.userError s!"Changed type or proof of repeated theorem: {n}"
  let (_, st) := ((names.forM CollectAxioms.collect).run checked).run {}
  -- The stock collector silently skips a missing constant. Check every name.
  for n in st.visited do
    unless (checked.checked.get.find? n).isSome do
      throw <| IO.userError s!"Missing transitive dependency {n}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for n in st.axioms do
    unless allowed.contains n do throw <| IO.userError s!"Unexpected axiom {n}"
  let tower ← checkRoute checked `Critical.Paper.tower
    [`Critical.Gaetz.dual_no_fusion, `Critical.Gaetz.eventually_components,
     `Critical.Gaetz.RegularBlock.stabilizer_acts, `Critical.Gaetz.fixed_pivot_one,
     `Critical.Descent.deficit_sum, `Critical.Descent.descend_pivot, `Critical.Gaetz.glue_wreath]
    [`Critical.DualTower.classification, `Critical.RingDual.classification,
     `Critical.Gaetz.tower_classification, `Critical.Gaetz.standard_tower,
     `Critical.Gaetz.standard_wreath_branching, `Critical.Gaetz.of_standard_branching,
     `Critical.Gaetz.HasYoungBranching, `Critical.Gaetz.WreathBranching,
     `Critical.Gaetz.StandardInitialSegments]
  let count ← isolateTower base tower declarations owners
  let _ ← checkRoute checked `TorsionRealization.Paper.displayed_modulus
    [`TorsionRealization.simultaneous_modulus, `TorsionRealization.Design.six_all_large,
     `TorsionRealization.Design.all_large_copies, `TorsionRealization.Design.interpolate,
     `TorsionRealization.Design.full_progression, `TorsionRealization.Core.Lines.six_star,
     `TorsionRealization.Round.sparse_switch, `TorsionRealization.Round.generator_budget] []
  IO.println s!"Checked all {modules} proof modules from the three paper roots."
  IO.println s!"Replayed the tower classification separately with only its {count} local declarations."
  IO.println "Verified dependencies of the class-function descent and the exact design modulus."
  IO.println s!"Verified {selected.size} audited names as local theorems."
  IO.println s!"Matched and separately replayed {duplicates.size} repeated theorem declarations."
  IO.println s!"Excluded {helpers.size} unused compiler recursion helpers with logical counterparts."
  IO.println s!"Checked the transitive dependencies of all local declarations ({st.visited.size} names total)."
  IO.println s!"Axiom closure: {allowed.filter (fun n => st.axioms.contains n)}"
  IO.println s!"Kernel replay passed for {declarations.size} declarations, including {theorems} theorems."
