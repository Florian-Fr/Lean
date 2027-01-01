#!/usr/bin/env bash
# Build the paper package (and the packages it requires), check the axioms of the paper's results,
# and replay the paper, chessboard, and Volovikov modules through Lean's kernel.
# The dependencies also have their own scripts in ../../lib/scripts/verify.sh and ../2612.02152/scripts/verify.sh
# (../../scripts/verify-all.sh runs both).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
mapfile -t volovikov_modules < <(
  sed -n 's/^import \(TopComb\.Volovikov\..*\)$/\1/p' ../../lib/Audit/VolovikovSphere.lean
)
lake --wfail build AffineTverbergType "${volovikov_modules[@]/#/+}"
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Chessboard library declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/Chessboard.lean
echo "Volovikov library declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/VolovikovSphere.lean
echo "Replaying the paper, chessboard, and Volovikov modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `AffineTverbergType` only re-exports imports and has no declarations of its own, so it is
# skipped.
lake env bash -eu -c '
  { printf "%s\n" "$@";
    find AffineTverbergType -name "*.lean";
    find ../../lib/TopComb/Combinatorics/Chessboard -name "*.lean" |
      sed -e "s|../../lib/||"; } |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
' _ "${volovikov_modules[@]}"
echo "Paper verification passed."
