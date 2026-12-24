#!/usr/bin/env bash
# Check Schwarz genus for group actions and its audit.
set -euo pipefail

skip_replay=false
case "${1:-}" in
  "") ;;
  --skip-replay) skip_replay=true; shift ;;
  *) echo "Usage: $0 [--skip-replay]" >&2; exit 2 ;;
esac
if (($#)); then
  echo "Usage: $0 [--skip-replay]" >&2
  exit 2
fi

cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

echo "Toolchain"
lake env lean --version
modules=(
  TopComb.Index.GroupGenus
  TopComb.Index.GroupGenusOne
  TopComb.Index.GroupGenusCompact
  TopComb.Index.GroupGenusGIndex
  TopComb.Index.GroupGenusJoin
  TopComb.Index.GroupGenusZ2
)
echo "Building Schwarz genus modules with warnings as errors"
lake --wfail build "${modules[@]}"
echo "Public statements and transitive axioms"
lake env lean -DautoImplicit=false -Dwarn.sorry=true -DwarningAsError=true Audit/GroupGenus.lean

if "$skip_replay"; then
  echo "Kernel replay skipped (--skip-replay)."
  echo "Schwarz genus build and axiom audit passed."
else
  echo "Replaying Schwarz genus modules through Lean's kernel"
  for module in "${modules[@]}"; do
    lake env "${LEANCHECKER:-leanchecker}" -v "$module"
  done
  echo "Schwarz genus verification passed."
fi
