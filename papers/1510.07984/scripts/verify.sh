#!/usr/bin/env bash
# Build the package, audit the transitive axioms, and replay through Lean's kernel the modules of
# this paper (five in the package, twelve in the library).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build TverbergViaConstraints
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/TverbergNumbers.lean
modules=(
  TopComb.Tverberg.NumberBasic
  TopComb.Tverberg.Number
  TopComb.Tverberg.NumberLower
  TopComb.Tverberg.VanKampenFlores
  TopComb.Tverberg.Constraints.RainbowComplex
  TopComb.NumberTheory.BertrandSharp
  TopComb.Polytope.Skeleton
  TopComb.Polytope.Cells
  TopComb.Polytope.Connectivity
  TopComb.Barycenter.Constraint
  TopComb.Barycenter.Config
  TopComb.Barycenter.Dobbins
  TverbergViaConstraints.Section2
  TverbergViaConstraints.Results
  TverbergViaConstraints.Section5
  TverbergViaConstraints.PrimeBounds
  TverbergViaConstraints.Examples
)
for module in "${modules[@]}"; do
  if [[ -n "${LEANCHECKER:-}" ]]; then
    lake env "$LEANCHECKER" -v "$module"
  else
    TVC_REPLAY_MODULE="$module" lake env lean KernelReplay.lean
  fi
done
echo "arXiv:1510.07984 verification passed."
