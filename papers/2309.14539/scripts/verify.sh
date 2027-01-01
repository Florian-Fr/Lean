#!/usr/bin/env bash
# Build the package, audit the statements, and replay its modules through Lean's kernel.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build ColorfulBU
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
for audit in BorsukUlam SignedMatching HalfSpace JoinSphere BorsukDegree; do
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true "../../lib/Audit/$audit.lean"
done
echo "Replaying the paper's modules through Lean's kernel"
lake env bash -eu -c '
  find ColorfulBU -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Replaying the supporting library modules through Lean's kernel"
for module in TopComb.BorsukUlamSurjective TopComb.Combinatorics.SignedMatching \
    TopComb.MassPartition.HalfSpace TopComb.Covering.JoinSphere TopComb.Covering.JoinSpine \
    TopComb.Simplicial.FineSubdivision TopComb.Covering.JoinSphereHomeomorph \
    TopComb.Simplicial.SphereFaces PaperLib.Analysis.BrouwerDegree.Borsuk \
    TopComb.Index.BorsukDegree; do
  lake env "${LEANCHECKER:-leanchecker}" -v "$module"
done
echo "Paper verification passed."
