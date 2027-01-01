#!/usr/bin/env bash
# Build the paper package (and the library it requires), check the axioms of the paper's results,
# and replay the paper's own modules through Lean's kernel. The library's modules are checked by
# ../../lib/scripts/verify.sh (or ../../scripts/verify-all.sh, which runs both).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build AdmissiblePrescribable
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Replaying the paper's modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `AdmissiblePrescribable` only re-exports imports and has no declarations of its own
# (leanchecker segfaults on it), so it is skipped; `AdmissiblePrescribable.Main` imports Theorem 1.3.
lake env bash -eu -c '
  find AdmissiblePrescribable -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Paper verification passed."
