#!/usr/bin/env bash
# Build and audit the dihedral zero theorem without a sign condition, then replay its modules.
set -euo pipefail
skip_replay=false
case "${1:-}" in
  "") ;;
  --skip-replay) skip_replay=true; shift ;;
  *) echo "Usage: $0 [--skip-replay]" >&2; exit 2 ;;
esac
if (( $# != 0 )); then
  echo "Usage: $0 [--skip-replay]" >&2
  exit 2
fi
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
# Use the same list for the build and the kernel replay.
modules=(
  TopComb.Index.Dihedral.NonfreeHomotopy
  TopComb.Index.Dihedral.FixedTarget
  TopComb.Index.Dihedral.HomotopyData
  TopComb.Index.Dihedral.UnshieldedHomotopy
  TopComb.Index.Dihedral.Theta0
  TopComb.Index.Dihedral.Theta1
  TopComb.Index.Dihedral.Unshielded
)
echo "Toolchain"
lake env lean --version
lake --wfail build "${modules[@]}"
echo "Declarations and transitive axioms"
lake env lean -DautoImplicit=false -Dwarn.sorry=true -DwarningAsError=true \
  Audit/DihedralUnshielded.lean
if "$skip_replay"; then
  echo "Kernel replay skipped (--skip-replay)."
  echo "Build and axiom audit passed."
  exit 0
fi
echo "Replaying the dihedral homotopy and zero-theorem modules through Lean's kernel"
# One module per process limits peak memory during replay.
for module in "${modules[@]}"; do
  lake env "${LEANCHECKER:-leanchecker}" -v "$module"
done
echo "Dihedral unshielded verification passed."

