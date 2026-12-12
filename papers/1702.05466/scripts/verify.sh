#!/usr/bin/env bash
# Build the paper package (and the packages it requires), check the axioms of the paper's results,
# and replay the paper and chessboard modules through Lean's kernel. The other dependency modules
# are checked by their own scripts: ../../lib/scripts/verify.sh and ../2612.02152/scripts/verify.sh
# (../../scripts/verify-all.sh runs both).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build AffineTverbergType
echo "Declarations and transitive axioms"
lake env lean -DwarningAsError=true Audit.lean
echo "Chessboard library declarations and transitive axioms"
lake env lean -DwarningAsError=true ../../lib/Audit/Chessboard.lean
echo "Replaying the paper and chessboard modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `AffineTverbergType` only re-exports imports and has no declarations of its own, so it is
# skipped.
lake env bash -eu -c '
  { find AffineTverbergType -name "*.lean";
    find ../../lib/TopComb/Combinatorics/Chessboard -name "*.lean" |
      sed -e "s|../../lib/||"; } |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
'
echo "Paper verification passed."
