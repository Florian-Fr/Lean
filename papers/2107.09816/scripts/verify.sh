#!/usr/bin/env bash
# Check the paper and its shared coupled-embedding, product-chart and multijet modules.
# The other library modules are checked by ../../lib/scripts/verify.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build CoupledEmbeddability
echo "Paper declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Shared coupled-embedding declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/Coupled.lean
echo "Shared product-chart declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/ProductCharts.lean
echo "Shared multijet declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/Multijet.lean
echo "Replaying the paper and shared modules through Lean's kernel"
# The root module contains imports only. Each declaration-bearing module gets a separate process.
lake env bash -eu -c '
  {
    find CoupledEmbeddability -name "*.lean" | sed -e "s/\.lean$//" -e "s|/|.|g"
    find ../../lib/TopComb/Coupled ../../lib/TopComb/Manifold/Multijet -name "*.lean" |
      sed -e "s|^../../lib/||" -e "s/\.lean$//" -e "s|/|.|g"
    echo TopComb.Manifold.ProductCharts
  } | sort | xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Paper, coupled-embedding, product-chart and multijet verification passed."
