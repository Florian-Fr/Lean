#!/usr/bin/env bash
# Build the paper package (and the library it requires), check the axioms of the paper's results,
# run the small computational examples, and replay the paper's own modules through Lean's kernel.
# The library's modules are checked by ../../lib/scripts/verify.sh (or ../../scripts/verify-all.sh,
# which runs both). After the build, scripts/check-export.sh rechecks the endpoints with Nanoda.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build TopologicalFLM
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Running the small computational examples"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Examples.lean
echo "Replaying the paper's modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module `TopologicalFLM`
# only re-exports imports (leanchecker segfaults on modules without declarations of their own), so
# it is skipped.
lake env bash -eu -c '
  find TopologicalFLM -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Paper verification passed."
