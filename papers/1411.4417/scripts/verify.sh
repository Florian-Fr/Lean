#!/usr/bin/env bash
# Build the package, audit the transitive axioms, and replay through Lean's kernel the modules of
# this paper (one in the package, eleven in the library).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build ConstrainedBarycenters
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Replaying the paper's modules through Lean's kernel"
# One process per module, to limit peak memory. The root module `ConstrainedBarycenters` only
# re-exports imports and has no declarations of its own, so it is skipped.
modules=(
  TopComb.Prime.Regular
  TopComb.Prime.Volovikov
  TopComb.Prime.Cyclic
  TopComb.Volovikov.Assembly
  TopComb.Volovikov.FreeRepresentation
  TopComb.Polytope.Skeleton
  TopComb.Polytope.Cells
  TopComb.Polytope.Connectivity
  TopComb.Barycenter.Constraint
  TopComb.Barycenter.Config
  TopComb.Barycenter.Dobbins
  ConstrainedBarycenters.Results
)
for module in "${modules[@]}"; do
  if [[ -n "${LEANCHECKER:-}" ]]; then
    lake env "$LEANCHECKER" -v "$module"
  else
    CB_REPLAY_MODULE="$module" lake env lean KernelReplay.lean
  fi
done
echo "arXiv:1411.4417 verification passed."
