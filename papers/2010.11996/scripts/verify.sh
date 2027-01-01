#!/usr/bin/env bash
# Build the paper, audit its statements and shared results, and replay their modules.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build SpacesOfEmbeddings
echo "Paper declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Shared embedding declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/Embedding.lean
echo "Shared product and height declarations and transitive axioms"
lake build $(sed -n "s/^import //p" ../../lib/Audit/Products.lean)
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/Products.lean
echo "Replaying the paper and shared modules through Lean's kernel"
# The root module contains imports only. Each declaration-bearing module gets a separate process.
lake env bash -eu -c '
  {
    find SpacesOfEmbeddings -name "*.lean" | sed -e "s/\.lean$//" -e "s|/|.|g"
    find ../../lib/TopComb/Embedding -name "*.lean" |
      sed -e "s|^../../lib/||" -e "s/\.lean$//" -e "s|/|.|g"
    echo TopComb.Index.Crosspolytope
    echo TopComb.Index.Joined
    echo TopComb.Index.Products.HeightGE
    echo TopComb.Cohomology.ModTwo.CrossDetection
  } | sort | xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Paper and shared module verification passed."
