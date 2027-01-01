#!/usr/bin/env bash
# Run from any directory. The two library audits also list the modules to replay.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build KushkuleyBalanov
echo "Declarations and transitive axioms"
for audit in Audit*.lean ../../lib/Audit/KushkuleyBalanov*.lean; do
  lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true "$audit"
done
echo "Replaying the book and library modules through Lean's kernel"
lake env bash -euo pipefail -c '
  {
    find KushkuleyBalanov -name "*.lean" | sed -e "s/\.lean$//" -e "s|/|.|g"
    sed -n "s/^import \\(TopComb\\..*\\)$/\\1/p" ../../lib/Audit/KushkuleyBalanov*.lean
  } | sort -u | xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Package verification passed."
