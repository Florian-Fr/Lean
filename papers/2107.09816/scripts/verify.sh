#!/usr/bin/env bash
# Build the paper, audit its statements and the shared coupled-embedding and product-chart results,
# and replay their modules. The other library modules it uses are checked by
# ../../lib/scripts/verify.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build CoupledEmbeddability
echo "Paper declarations and transitive axioms"
lake env lean -DwarningAsError=true Audit.lean
echo "Shared coupled-embedding declarations and transitive axioms"
lake env lean -DwarningAsError=true ../../lib/Audit/Coupled.lean
echo "Shared product-chart declarations and transitive axioms"
lake env lean -DwarningAsError=true ../../lib/Audit/ProductCharts.lean
echo "Replaying the paper, shared coupled-embedding and product-chart modules through Lean's kernel"
# The root module contains imports only. Each declaration-bearing module gets a separate process.
lake env bash -eu -c '
  {
    find CoupledEmbeddability -name "*.lean" | sed -e "s/\.lean$//" -e "s|/|.|g"
    find ../../lib/TopComb/Coupled -name "*.lean" |
      sed -e "s|^../../lib/||" -e "s/\.lean$//" -e "s|/|.|g"
    echo TopComb.Manifold.ProductCharts
  } | sort | xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
'
echo "Paper, shared coupled-embedding and product-chart verification passed."
