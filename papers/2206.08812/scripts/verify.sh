#!/usr/bin/env bash
# Build the paper package (and the packages it requires), check the axioms of the paper's results,
# and replay through Lean's kernel the paper's own modules and the three library modules that this
# paper added or extended. The library (../../lib) is checked by its own script,
# ../../lib/scripts/verify.sh (../../scripts/verify-all.sh runs both).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build VietorisThickening
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true Audit.lean
echo "Replaying the paper's modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `VietorisThickening` only re-exports imports and has no declarations of its own, so it is
# skipped. The library modules `TopComb.Nerve.HomotopyNerveMap` (extended by
# `exists_homotopyEquiv_stage`), `TopComb.Nerve.LevelN` and `TopComb.Nerve.LevelNSharp` are
# replayed as well.
lake env bash -eu -c '
  {
    find VietorisThickening -name "*.lean" | sed -e "s/\.lean$//" -e "s|/|.|g" | sort
    printf "%s\n" TopComb.Nerve.HomotopyNerveMap TopComb.Nerve.LevelN TopComb.Nerve.LevelNSharp
  } | xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Paper verification passed."
