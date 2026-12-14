import LeanChecker

/-!
Kernel replay of one module through the official LeanChecker API. The mathematical modules
do not import this verification driver.
-/

open Lean

unsafe def replayFairSplittingsModule : IO Unit := do
  initSearchPath (← findSysroot)
  let some target ← IO.getEnv "FAIR_SPLITTINGS_REPLAY_MODULE" |
    throw <| IO.userError "Set FAIR_SPLITTINGS_REPLAY_MODULE to the module to replay."
  let m := target.toName
  if m.isAnonymous then
    throw <| IO.userError "The replay module name is empty."
  IO.println s!"replaying {m}"
  replayFromImports m
  IO.println s!"passed {m}"

#eval replayFairSplittingsModule
