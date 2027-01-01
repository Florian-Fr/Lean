#!/usr/bin/env bash
# Build the package and the packages it requires, audit the statements and their axioms, and replay
# the paper's modules through Lean's kernel. The required packages are checked by their own
# scripts: ../../lib/scripts/verify.sh and ../2609.10402/scripts/verify.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build SignRank
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true AuditGHDLogBound.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true AuditOrderTypes.lean
echo "Replaying the paper's modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module `SignRank` only
# re-exports imports and has no declarations of its own, so it is skipped.
lake env bash -eu -c '
  find SignRank -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Paper verification passed."
