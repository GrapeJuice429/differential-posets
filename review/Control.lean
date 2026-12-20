import Lean
import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init}] {} (trustLevel := 0) (loadExts := false)
  let good : TheoremVal :=
    {name := `GoodControl, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro}
  let bad : TheoremVal := {good with name := `BadControl, type := mkConst ``False}
  let checked ← base.replay (({} : Std.HashMap Name ConstantInfo).insert good.name (.thmInfo good))
  unless checked.contains good.name do throw <| IO.userError "Positive control absent"
  let accepted ← try
    discard <| base.replay (({} : Std.HashMap Name ConstantInfo).insert bad.name (.thmInfo bad))
    pure true
  catch e =>
    IO.println s!"Expected kernel rejection for negative control: {e}"
    pure false
  if accepted then throw <| IO.userError "Negative control accepted"
  IO.println "PASS: positive control checked and negative control rejected"
