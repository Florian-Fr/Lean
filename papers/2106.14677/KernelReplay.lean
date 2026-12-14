import LeanChecker

/-!
# Kernel replay for arXiv:2106.14677

This verification-only driver calls the installed `leanchecker` implementation's
`replayFromImports`. It performs its kernel replay without the CLI's recursive scan of all
compiled modules on the search path. Each invocation checks one selected module; the driver
is not imported by any mathematical module.
-/

open Lean

unsafe def replayProjectiveCodesModule : IO Unit := do
  initSearchPath (← findSysroot)
  let some target ← IO.getEnv "PROJECTIVE_CODES_REPLAY_MODULE" |
    throw <| IO.userError "PROJECTIVE_CODES_REPLAY_MODULE must name the module to replay"
  let m := target.toName
  if m.isAnonymous then
    throw <| IO.userError "The replay module name must be nonempty"
  IO.println s!"replaying {m}"
  replayFromImports m
  IO.println s!"passed {m}"

#eval replayProjectiveCodesModule
