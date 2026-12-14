#!/usr/bin/env bash
# Build the package, audit the statements, and replay the paper's modules and the library modules
# written for it through Lean's kernel. Other shared library results are checked by
# ../../lib/scripts/verify.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build BeyondPrimePowers
lake build TopComb.Volovikov.FreeRepresentation
echo "Declarations and transitive axioms"
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
echo "Shared declarations and transitive axioms (join test map audit)"
lake env lean -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/JoinTestMap.lean
echo "Replaying the paper's modules and the join test map through Lean's kernel"
modules=(
  TopComb.Tverberg.JoinTestMap
  TopComb.Connectivity.IJoin
  BeyondPrimePowers.Basic
  BeyondPrimePowers.JoinConnectivity
  BeyondPrimePowers.Section3
  BeyondPrimePowers.Section4
  BeyondPrimePowers.Section5
  BeyondPrimePowers.Section6
)
# The root module contains imports only. Each declaration-bearing module is replayed separately.
printf '%s\n' "${modules[@]}" |
  lake env xargs -n 1 -P "${REPLAY_JOBS:-1}" \
    sh -c 'BEYOND_PRIME_POWERS_REPLAY_MODULE="$1" lean KernelReplay.lean' _
echo "arXiv:2005.05251 verification passed."
