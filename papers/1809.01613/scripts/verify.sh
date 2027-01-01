#!/usr/bin/env bash
# Build the package and its dependencies, audit the statements, and replay the paper's modules
# and the two library modules on simplices and affine images through Lean's kernel.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build SkeletonBarycenters
# The library audit also checks the polytope modules of arXiv:1607.01003.
lake build TopComb.Polytope.BoundaryCx TopComb.Polytope.Cyclic TopComb.Polytope.Neighborly
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/Polytope.lean
echo "Replaying the library and paper modules through Lean's kernel"
# One exact module name per process: leanchecker starts concurrent import tasks for all modules
# matching a prefix, which can exhaust memory.
for module in TopComb.Polytope.Simplex TopComb.Polytope.Image; do
  lake env "${LEANCHECKER:-leanchecker}" -v "$module"
done
for source in SkeletonBarycenters/*.lean; do
  module="${source%.lean}"
  module="${module//\//.}"
  lake env "${LEANCHECKER:-leanchecker}" -v "$module"
done
# The import-only root is checked by lake build; it introduces no proof terms.
echo "Paper verification passed."
