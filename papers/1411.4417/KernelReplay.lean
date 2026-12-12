import LeanChecker

/-!
# Kernel replay of the modules of arXiv:1411.4417

This verification-only driver calls the installed `leanchecker` implementation's
`replayFromImports`. It performs exactly its kernel replay while avoiding the command line tool's
recursive scan of every `.olean` on the search path. It is not imported by any mathematical
module. Each invocation checks one selected module, as requested by the verification script, so
imported regions can be reclaimed between processes.
-/

open Lean

unsafe def replayConstrainedBarycentersModule : IO Unit := do
  initSearchPath (← findSysroot)
  let some target ← IO.getEnv "CB_REPLAY_MODULE" |
    throw <| IO.userError "CB_REPLAY_MODULE must name the module to replay"
  let m := target.toName
  if m.isAnonymous then
    throw <| IO.userError "The replay module name must be nonempty"
  IO.println s!"replaying {m}"
  replayFromImports m
  IO.println s!"passed {m}"

#eval replayConstrainedBarycentersModule
