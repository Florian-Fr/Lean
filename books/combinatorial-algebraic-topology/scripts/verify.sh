#!/usr/bin/env bash
# Build the package, audit the statements, and replay the package's modules through Lean's kernel.
# Shared library results are checked by ../../lib/scripts/verify.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build CombinatorialAlgebraicTopology
echo "Declarations and transitive axioms"
for audit in Audit*.lean; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$audit"
done
echo "Replaying the package's modules through Lean's kernel"
if [[ -d CombinatorialAlgebraicTopology ]]; then
  lake env bash -eu -c '
    find CombinatorialAlgebraicTopology -name "*.lean" |
      sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
      xargs -n 1 -P "${REPLAY_JOBS:-1}" "${LEANCHECKER:-leanchecker}" -v
  '
fi
echo "Package verification passed."
