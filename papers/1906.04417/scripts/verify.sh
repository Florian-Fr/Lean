#!/usr/bin/env bash
# Build, guard transitive axioms, and replay the paper, motion-planning and Hobby–Rice modules in
# the kernel.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build NonlinearLL
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
(
  cd ../../lib
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit/MotionPlanning.lean
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit/HobbyRice.lean
)
# Each invocation checks one module and limits peak memory. Dependencies are
# kernel-checked at their own package boundary; no native_decide is used here.
while IFS= read -r module; do
  lake env "${LEANCHECKER:-leanchecker}" -v "$module"
done < <(
  find NonlinearLL -name '*.lean' | sed -e 's/\.lean$//' -e 's|/|.|g' | sort
  find ../../lib/TopComb/MotionPlanning ../../lib/TopComb/HobbyRice -name '*.lean' |
    sed -e 's|^../../lib/||' -e 's/\.lean$//' -e 's|/|.|g' | sort
)
echo "NonlinearLL verification passed."

