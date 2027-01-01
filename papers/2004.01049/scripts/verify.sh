#!/usr/bin/env bash
# Strict build, statement and axiom audit, and kernel replay of the paper modules and of the
# vendored PaperLib modules of the Jordan curve theorem that they import.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mapfile -t modules < <(
  for path in Drawable/*.lean; do
    module="${path%.lean}"
    printf '%s\n' "${module//\//.}"
  done
)
lake --wfail build Drawable "${modules[@]}"
lake env bash -euo pipefail -s -- "${modules[@]}" <<'VERIFY'
echo "Toolchain"
lean --version
echo "Declarations and transitive axioms"
lean -DautoImplicit=false -DwarningAsError=true Audit.lean
echo "Replaying the paper modules through Lean's kernel"
printf '%s\n' "$@" | xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" \
    sh -c 'if [ -n "${LEANCHECKER:-}" ]; then exec "$LEANCHECKER" -v "$1"; fi; DRAWABLE_REPLAY_MODULE="$1" lean KernelReplay.lean' _
VERIFY
echo "Vendored Jordan curve theorem: build and kernel replay"
# Unmodified copies under ../../lib/Vendor/PaperLib (see the NOTICE there): the import closure
# of `PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Jordan` beyond Mathlib.
lake build PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Jordan
lake env bash -euo pipefail -c '
  (cd ../../lib/Vendor && find PaperLib/Combinatorics/GraphMinor/RobertsonSeymour -name "*.lean") |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" \
      sh -c "if [ -n \"\${LEANCHECKER:-}\" ]; then exec \"\$LEANCHECKER\" -v \"\$1\"; fi; DRAWABLE_REPLAY_MODULE=\"\$1\" lean KernelReplay.lean" _
'
echo "Paper verification passed."
