#!/usr/bin/env bash
# Build the package and its dependencies, audit the statements, and replay the paper's modules.
# Shared library results are checked by ../../lib/scripts/verify.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build IntersectionPatterns
echo "Declarations and transitive axioms"
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
echo "Replaying the paper's modules through Lean's kernel"
# The root module only re-exports imports and has no declarations of its own.
lake env bash -eu -c '
  find IntersectionPatterns -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
'
echo "Paper verification passed."
