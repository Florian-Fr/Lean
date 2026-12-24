#!/usr/bin/env bash
# Check Bukh–Cox code constructions and their axiom audit.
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
mapfile -t modules < <(
  find TopComb/OddMaps/BukhCox -name '*.lean' |
    sed -e 's/\.lean$//' -e 's|/|.|g' | sort
)
modules=(TopComb.OddMaps.BlockSimplex "${modules[@]}")
echo "Building Bukh–Cox modules with warnings as errors"
lake --wfail build "${modules[@]}"
echo "Public statements and transitive axioms"
lake env lean -DautoImplicit=false -Dwarn.sorry=true -DwarningAsError=true Audit/BukhCox.lean

if "$skip_replay"; then
  echo "Kernel replay skipped (--skip-replay)."
  echo "Bukh–Cox build and axiom audit passed."
else
  echo "Replaying Bukh–Cox modules through Lean's kernel"
  for module in "${modules[@]}"; do
    lake env "${LEANCHECKER:-leanchecker}" -v "$module"
  done
  echo "Bukh–Cox verification passed."
fi
