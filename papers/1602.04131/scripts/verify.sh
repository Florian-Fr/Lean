#!/usr/bin/env bash
# Build the paper package, audit its results and replay its modules through Lean's kernel.
# The shared library has its own verification script at ../../lib/scripts/verify.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build EuclideanRips
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Replaying the paper's modules through Lean's kernel"
# The root module only re-exports imports and has no declarations of its own.
lake env bash -eu -c '
  find EuclideanRips -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
# Library modules of Section 5: the fiber and nerve lemmas, contractibility from compact subsets
# and Hausmann's theorem, and the Dranishnikov–Repovš theorem for Theorem III. The fiber and nerve
# lemmas are guarded in Audit.lean.
shared_modules=(
  TopComb.Nerve.FiberLemma
  TopComb.Nerve.NerveLemma
  TopComb.Connectivity.CompactSubsets
  TopComb.Rips.Hausmann
  TopComb.Simplicial.EdgePathTree
  TopComb.Simplicial.GridCycles
  TopComb.Simplicial.ConeGluing
  TopComb.Simplicial.PresentationComplex
  TopComb.Simplicial.PresentationR4
)
lake --wfail build "${shared_modules[@]/#/+}"
echo "Shared declarations and transitive axioms (Hausmann audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/Hausmann.lean
echo "Shared declarations and transitive axioms (Dranishnikov–Repovš audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/PresentationR4.lean
echo "Replaying the shared modules through Lean's kernel"
printf '%s\n' "${shared_modules[@]}" |
  lake env xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
echo "Paper verification passed."
