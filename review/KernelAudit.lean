import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

open Lean

def failCheck {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def kind (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

structure ReadResult where
  data : Std.HashMap Name ModuleData := {}
  ext : NameSet := {}

def getNames (label : String) : IO NameSet := do
  let cases := (← IO.getEnv "REVIEW_CASES").getD ".."
  return NameSet.ofList ((← IO.FS.lines s!"{cases}/{label}.mods").toList.map String.toName)

def gather (roots : List Name) (allMods : NameSet) : IO ReadResult := do
  let mut queue := roots
  let mut r : ReadResult := {}
  while !queue.isEmpty do
    let m := queue.head!
    queue := queue.tail!
    if r.data.contains m || r.ext.contains m then continue
    if !allMods.contains m then
      unless m.getRoot == `Mathlib || m.getRoot == `Init do
        failCheck s!"Unexpected external dependency {m}"
      r := {r with ext := r.ext.insert m}
      continue
    let path : System.FilePath := s!".lake/build/lib/lean/{m}.olean"
    let (o, _) ← readModuleData path
    if o.isModule then failCheck s!"Unexpected module-system archive {m}"
    if o.constNames != o.constants.map (·.name) then failCheck s!"Name mismatch in {m}"
    r := {r with data := r.data.insert m o}
    queue := o.imports.toList.map (·.module) ++ queue
  return r

def replayPaper (label : String) (roots : List Name) : IO Unit := do
  let allMods ← getNames "All"
  let expect ← getNames label
  let r ← gather roots allMods
  unless r.data.size == expect.size && expect.toList.all (r.data.contains ·) do
    failCheck s!"Mismatch between textual and compiled imports for {label}"
  IO.println s!"{label} imports {r.data.size} local modules and {r.ext.size} direct external modules"
  let imports := r.ext.toList.toArray.map (fun m => ({module := m} : Import))
  let base ← importModules imports {} (trustLevel := 0) (loadExts := false)
  unless base.header.trustLevel == 0 do failCheck "Invalid trust level"
  for m in base.header.modules do
    if allMods.contains m.module then failCheck s!"Project module in trusted base {m.module}"
  IO.println s!"{label} external trusted base {base.header.modules.size} modules, trust level {base.header.trustLevel}"
  let mut work : Std.HashMap Name ConstantInfo := {}
  let mut copies : Array (Name × TheoremVal) := #[]
  let mut generated : Array (Name × ConstantInfo) := #[]
  let mut hitsExt := 0
  let mut replaced := 0
  let mut entries := 0
  let mut extra := 0
  let output := (← IO.getEnv "REVIEW_LEDGERS").getD ".."
  let ledger ← IO.FS.Handle.mk s!"{output}/{label}.ledger" .write
  for (m, o) in r.data do
    extra := extra + o.extraConstNames.size
    for c in o.constants do
      entries := entries + 1
      let n := c.name
      if c.isAxiom then failCheck s!"Unexpected project axiom {n}"
      if c.isPartial || c.isUnsafe then
        generated := generated.push (m,c)
        let tag := if c.isUnsafe then "unsafe" else "partial"
        ledger.putStrLn s!"{m}\t{n}\t{kind c}\t{tag}"
        continue
      if let some orig := base.find? n <|> work[n]? then
        let isExt := (base.find? n).isSome
        if isExt then hitsExt := hitsExt + 1
        let .thmInfo old := orig | failCheck s!"Collision on non-theorem {n}"
        let .thmInfo new := c | failCheck s!"Collision on non-theorem {n}"
        unless old.type == new.type && old.levelParams == new.levelParams && old.all == new.all do
          failCheck s!"Non-interchangeable theorems {n}"
        if old.value != new.value then replaced := replaced + 1
        copies := copies.push (m,new)
        ledger.putStrLn s!"{m}\t{n}\t{kind c}\tduplicate\t{isExt}\t{old.value == new.value}"
        continue
      ledger.putStrLn s!"{m}\t{n}\t{kind c}\tlogical"
      work := work.insert n c
  ledger.flush
  let partials := (generated.filter (fun (_,c) => c.isPartial)).size
  IO.println s!"{label} raw={entries} safeUnique={work.size} unsafe={generated.size - partials} partial={partials} duplicateRows={copies.size} externalDuplicateRows={hitsExt} distinctProofCopies={replaced} extraConstNames={extra}"
  for k in ["theorem","definition","opaque","inductive","constructor","recursor","quotient","axiom"] do
    IO.println s!"{label} {k} {(work.toList.filter (fun (_,ci) => kind ci == k)).length}"
  unless work.size + generated.size + copies.size == entries do failCheck "Counts disagree"
  (← IO.getStdout).flush
  let checked ← base.replay work
  let mut names : Array Name := #[]
  for (n,c) in work do
    let some cc := checked.checked.get.find? n | failCheck s!"Missing after kernel replay {n}"
    unless kind c == kind cc && c.type == cc.type && c.levelParams == cc.levelParams &&
        c.value? true == cc.value? true do failCheck s!"Changed after kernel replay {n}"
    names := names.push n
  -- Every redundant entry is checked under its own fresh name.
  let mut withCopies := checked
  for (m,copy) in copies do
    let fresh := Name.num (`IndependentCopies ++ m) names.size
    let freshCopy := {copy with name := fresh, all := [fresh]}
    match withCopies.addDeclCore 0 (.thmDecl freshCopy) (cancelTk? := none) with
    | .ok env =>
      withCopies := env
      names := names.push fresh
    | .error _ => failCheck s!"Rejected alternate proof {copy.name} in {m}"
  let (_,s) := ((names.forM (fun n => CollectAxioms.collect n)).run withCopies).run {}
  IO.println s!"{label} kernel-checked={work.size} redundantProofsChecked={copies.size} reachableAxioms={s.axioms} visited={s.visited.size}"
  unless s.axioms.size == 3 && s.axioms.all (fun n => [`propext,`Quot.sound,`Classical.choice].contains n) do
    failCheck s!"Axiom mismatch {s.axioms}"
  for n in s.visited do
    if (withCopies.checked.get.find? n).isNone then failCheck s!"Unresolved dependency {n}"
  for (_,c) in generated do
    if s.visited.contains c.name then failCheck s!"Unsafe helper reached {c.name}"
    if !c.name.toString.endsWith "._unsafe_rec" then failCheck s!"Unexpected helper {c.name}"
    if !work.contains c.name.getPrefix then failCheck s!"Helper without logical parent {c.name}"
  IO.println s!"PASS {label}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let label::roots := args | failCheck "Give label followed by root(s)"
  replayPaper label (roots.map String.toName)
