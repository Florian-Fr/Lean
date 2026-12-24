/-
Runs Mathlib's environment linters (missing docstrings, unused arguments, `simp` normal form, ...)
on the declarations of the modules listed in a file. Called by `scripts/lint.sh`, which splits the
library into parts, since importing all of it at once needs much memory.

Usage: lake env lean --run scripts/lint.lean MODULES OUTPUT
Writes one line `linter<TAB>declaration<TAB>module<TAB>message` per finding to OUTPUT.
-/
import Batteries.Tactic.Lint
import Mathlib.Tactic.Linter

open Lean Core Batteries.Tactic.Lint

unsafe def main (args : List String) : IO Unit := do
  let [file, out] := args | throw <| IO.userError "usage: lint.lean MODULES OUTPUT"
  let modules := (← IO.FS.lines file).map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    |>.map (·.toName)
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (modules.map ({ module := · }) ++
    #[{ module := `Batteries.Tactic.Lint }, { module := `Mathlib.Tactic.Linter }]) {}
    (trustLevel := 1024) (loadExts := true) (leakEnv := true)
  let ctx := { fileName := "", fileMap := default, options := {} }
  Prod.fst <$> (CoreM.toIO · ctx { env }) do
    let env ← getEnv
    let idxs := modules.filterMap env.getModuleIdx?
    let all ← getDeclsInPackage `TopComb
    let decls := all.filter fun d => (env.getModuleIdxFor? d).any idxs.contains
    let linters ← getChecks (slow := true) (runAlways := none) (runOnly := none)
    let results ← lintCore decls linters
    let mut lines := #[]
    for (linter, found) in results do
      for (decl, msg) in found.toArray do
        let mod := (env.getModuleFor? decl).getD .anonymous
        let msg := ((← msg.toString).replace "\n" " ").replace "\t" " "
        lines := lines.push s!"{linter.name}\t{decl}\t{mod}\t{msg}"
    IO.FS.writeFile out ("\n".intercalate lines.toList ++ if lines.isEmpty then "" else "\n")
    IO.println s!"{modules.size} modules, {decls.size} declarations, {lines.size} findings"
  IO.Process.exit 0
