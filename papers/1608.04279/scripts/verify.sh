#!/usr/bin/env bash
# Build the paper package with warnings as errors, check the declarations and transitive axioms of
# the paper's results and of the library results it uses, and replay through Lean's kernel the
# package's modules and the library modules written for this paper.
# The rest of the library (../../lib) is checked by its own script, ../../lib/scripts/verify.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build ReayThrackles
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Supporting library audits"
for area in Reay ThrackleIncidence; do
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true "../../lib/Audit/$area.lean"
done
echo "Replaying the modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `ReayThrackles` only re-exports imports and has no declarations of its own, so it is skipped.
lib_modules=(
  TopComb.Combinatorics.Fisher
  TopComb.Combinatorics.ProjectivePlane
  TopComb.Convex.HyperplaneFace
  TopComb.Convex.Parabola
  TopComb.Convex.Trace
  TopComb.LinAlg.AffineCodimensionBound
)
lake env bash -eu -c '
  { printf "%s\n" "$@"
    find ReayThrackles -name "*.lean" | sed -e "s/\.lean$//" -e "s|/|.|g" | sort; } |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
' _ "${lib_modules[@]}"
echo "Paper verification passed."
