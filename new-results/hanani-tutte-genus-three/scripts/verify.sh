#!/usr/bin/env bash
# Build the package (and the packages it requires), check the axioms of its results,
# and replay the package's own modules through Lean's kernel. The library it builds on (../../lib) is
# checked by its own script, ../../lib/scripts/verify.sh (../../scripts/verify-all.sh runs both).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build HananiTutteGenusThree
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Replaying the package's modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `HananiTutteGenusThree` only re-exports imports and has no declarations of its own, so it is
# skipped.
lake env bash -euo pipefail -c '
  find HananiTutteGenusThree -type f -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | LC_ALL=C sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Verification passed."
