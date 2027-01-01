#!/usr/bin/env bash
# Check this paper against the repository's pinned Mathlib, then replay its proof modules.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build Minkowski
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true -DautoImplicit=false Audit.lean
lake env bash -eu -c '
  find Minkowski -name "*.lean" | sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Minkowski complexes verification passed."
