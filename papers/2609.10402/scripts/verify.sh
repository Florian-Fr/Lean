#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build
echo "Declarations and transitive axioms"
lake env lean -DwarningAsError=true Audit.lean
echo "Running the small computational examples"
lake env lean -DwarningAsError=true Examples.lean
echo "Replaying the project modules through Lean's kernel"
# Use a separate process for each module to limit peak memory.
lake env bash -eu -c '
  for source in TopologicalFLM/*.lean; do
    name=${source##*/}
    echo "TopologicalFLM.${name%.lean}"
  done | xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
'
echo "Project verification passed."

