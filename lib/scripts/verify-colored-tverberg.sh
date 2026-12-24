#!/usr/bin/env bash
# Check the optimal colored Tverberg modules (TopComb/ColoredTverberg) and their audit.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
modules=()
for source in TopComb/ColoredTverberg/*.lean; do
  module="${source%.lean}"
  modules+=("${module//\//.}")
done
lake build "${modules[@]}"
echo "Public statements and transitive axioms"
lake env lean -DautoImplicit=false -Dwarn.sorry=true -DwarningAsError=true Audit/ColoredTverberg.lean
echo "Replaying every module through Lean's kernel"
# One exact module per process avoids concurrent import/replay of an entire prefix.
for module in "${modules[@]}"; do
  lake env "${LEANCHECKER:-leanchecker}" -v "$module"
done
echo "Optimal colored Tverberg verification passed."
