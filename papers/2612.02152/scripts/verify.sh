#!/usr/bin/env bash
# Build everything, check the trusted statements' axioms, and replay all project modules
# (including the vendored PaperLib closure) through Lean's kernel.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build AdmissiblePrescribable PaperLib
echo "Declarations and transitive axioms"
lake env lean -DwarningAsError=true Audit.lean
echo "Replaying the project modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `AdmissiblePrescribable` only re-exports imports and has no declarations of its own (leanchecker
# segfaults on it), so it is skipped; `AdmissiblePrescribable.Main` imports everything.
lake env bash -eu -c '
  { find AdmissiblePrescribable -name "*.lean";
    (cd Vendor && find PaperLib -name "*.lean"); } |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
'
echo "Project verification passed."
