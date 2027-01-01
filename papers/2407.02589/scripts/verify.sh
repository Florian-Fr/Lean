#!/usr/bin/env bash
# Build the paper package (and the packages it requires), check the axioms of the paper's results,
# and replay the paper's own modules through Lean's kernel. The library it builds on (../../lib) is
# checked by its own script, ../../lib/scripts/verify.sh (../../scripts/verify-all.sh runs both).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build Youden
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true AuditCoverAmbiguous.lean
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true AuditCoverSurfaces.lean
echo "Replaying the paper's modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `Youden` only re-exports imports and has no declarations of its own, so it is
# skipped.
lake env bash -eu -c '
  find Youden -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Paper verification passed."
