#!/usr/bin/env bash
# Strict build, statement and axiom audits, and kernel replay of the paper and its constraint maps.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mapfile -t modules < <(
  for path in FairSplittings/*.lean; do
    module="${path%.lean}"
    printf '%s\n' "${module//\//.}"
  done
)
modules+=(TopComb.Spaces.ConstraintGeneral TopComb.Spaces.BlockConstraint)
lake --wfail build FairSplittings "${modules[@]}"
lake env bash -euo pipefail -s -- "${modules[@]}" <<'VERIFY'
echo "Toolchain"
lean --version
echo "Declarations and transitive axioms"
lean -DautoImplicit=false -DwarningAsError=true Audit.lean
echo "Constraint-map library audit"
lean -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/BlockConstraint.lean
echo "Replaying the paper and constraint-map library modules through Lean's kernel"
printf '%s\n' "$@" | xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" \
    sh -c 'if [ -n "${LEANCHECKER:-}" ]; then exec "$LEANCHECKER" -v "$1"; fi; FAIR_SPLITTINGS_REPLAY_MODULE="$1" lean KernelReplay.lean' _
echo "Paper verification passed."
VERIFY
