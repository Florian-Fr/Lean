#!/usr/bin/env bash
# Build the modules of this package, check the axioms of its results, and replay the modules of the
# library and of arXiv:1706.04876 that contain them through Lean's kernel. The rest of that package and
# the library are checked by their own scripts (../../scripts/verify-all.sh runs all of them).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build VietorisThickenings
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Replaying the modules of the results through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `VietorisThickenings` only re-exports imports and has no declarations of its own.
for module in OpenCoverWeakEquivalence OpenGeneralHomotopyEquivalence OpenReconstruction; do
  lake env "${LEANCHECKER:-leanchecker}" -v "MetricReconstruction.$module"
done
for file in ../../lib/TopComb/MetricThickening/Vietoris/*.lean; do
  module=$(basename "$file" .lean)
  lake env "${LEANCHECKER:-leanchecker}" -v "TopComb.MetricThickening.Vietoris.$module"
done
echo "Verification passed."
