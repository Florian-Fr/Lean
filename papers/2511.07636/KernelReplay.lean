import LeanChecker

/-!
# Kernel replay of the modules of the formalization of arXiv:2511.07636

This verification-only driver calls the installed `leanchecker` implementation's
`replayFromImports`. It performs exactly its kernel replay while avoiding the CLI's
recursive scan of every `.olean` on the search path. It is not imported by any
mathematical module. Each invocation checks one selected module, as requested by
the verification script, so imported regions can be reclaimed between processes.
-/

open Lean

unsafe def replayQuantifyingDiscontinuityModule : IO Unit := do
  initSearchPath (← findSysroot)
  let some target ← IO.getEnv "DISCONTINUITY_REPLAY_MODULE" |
    throw <| IO.userError "DISCONTINUITY_REPLAY_MODULE must name the module to replay"
  let m := target.toName
  if m.isAnonymous then
    throw <| IO.userError "The replay module name must be nonempty"
  IO.println s!"replaying {m}"
  replayFromImports m
  IO.println s!"passed {m}"

#eval replayQuantifyingDiscontinuityModule
