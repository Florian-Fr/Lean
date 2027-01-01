#!/usr/bin/env bash
# Build the library modules of this package, check the axioms of its results, and replay these
# modules through Lean's kernel. The rest of the library (../../lib) is checked by its own script,
# ../../lib/scripts/verify.sh (../../scripts/verify-all.sh runs both).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build RandomFlagComplexes
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Replaying the library modules of this package through Lean's kernel"
# The modules of this result among those on random graphs.
export FILES="/((Actual|Deferred|Newman|Collapse)[A-Za-z]*|AdaptiveHitBound|CoreLocalization\
|ExceptionalCliqueCount|GrowingDensityBound|PoissonPeeling|SubcriticalPeeling)\.lean$"
# Use a separate process for each module to limit peak memory. The root module
# `RandomFlagComplexes` only re-exports imports and has no declarations of its own, so it is skipped.
lake env bash -euo pipefail -c '
  (cd ../../lib && find TopComb/Probability/RandomGraph -type f -name "*.lean" | grep -E "$FILES") |
    sed -e "s/\.lean$//" -e "s|/|.|g" | LC_ALL=C sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Verification passed."
