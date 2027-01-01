#!/usr/bin/env bash
# Build the package, audit the transitive axioms, and replay through Lean's kernel the modules of
# this paper (ten in the package, thirty-two in the library).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build ColorfulWords
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Replaying the paper's modules through Lean's kernel"
# One process per module, to limit peak memory. The root module `ColorfulWords` only re-exports
# imports and has no declarations of its own, so it is skipped. The library modules are those
# imported, directly or transitively, by the package.
modules=(
  TopComb.Basic.Defs
  TopComb.Basic.Action
  TopComb.Spaces.Basic
  TopComb.Spaces.Deleted
  TopComb.Combinatorics.Tuple
  TopComb.Prescribable.Defs
  TopComb.Prescribable.Inputs
  TopComb.Convex.Kirchberger
  TopComb.Convex.StrongGeneralPosition
  TopComb.Por.Defs
  TopComb.Por.Occurs
  TopComb.Por.Tverberg
  TopComb.Por.StretchedSeq
  TopComb.Por.StretchedLeading
  TopComb.Por.StretchedColorful
  TopComb.Por.LevelGreedy
  TopComb.Por.LevelPair
  TopComb.Por.StretchedBridge
  TopComb.Por.StretchedConverse
  TopComb.Por.StretchedTuples
  TopComb.Por.StablePattern
  TopComb.Por.StablePair
  TopComb.Por.Ramsey
  TopComb.Por.Dominance
  TopComb.Por.DominantTerm
  TopComb.Por.DominantConverse
  TopComb.Por.Generic
  TopComb.Por.GenericLinear
  TopComb.Por.PLines
  TopComb.Por.Stretch
  TopComb.Por.Universal
  TopComb.Por.TverbergUniversal
  ColorfulWords.Defs
  ColorfulWords.Stretched
  ColorfulWords.Tverberg
  ColorfulWords.Propositions
  ColorfulWords.Alternation
  ColorfulWords.Example
  ColorfulWords.Chunks
  ColorfulWords.Graph
  ColorfulWords.Universal
  ColorfulWords.StrongPosition
)
for module in "${modules[@]}"; do
  if [[ -n "${LEANCHECKER:-}" ]]; then
    lake env "$LEANCHECKER" -v "$module"
  else
    CW_REPLAY_MODULE="$module" lake env lean KernelReplay.lean
  fi
done
echo "arXiv:2205.04776 verification passed."
