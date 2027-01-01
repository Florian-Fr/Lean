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
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true Audit.lean
echo "Shared declarations and transitive axioms (join test map audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/JoinTestMap.lean
echo "Shared declarations and transitive axioms (planar winding audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/PlanarWinding.lean
echo "Replaying the paper's modules and the join test map through Lean's kernel"
modules=(
  TopComb.Tverberg.JoinTestMap
  TopComb.Connectivity.IJoin
  TopComb.Planar.Angle
  TopComb.Planar.Winding
  TopComb.Planar.SimpleLoop
  TopComb.Planar.JordanIndex
  BeyondPrimePowers.Basic
  BeyondPrimePowers.Birch.Drawing
  BeyondPrimePowers.Birch.EdgeLabels
  BeyondPrimePowers.Birch.FinitePacking
  BeyondPrimePowers.Birch.SixVertices
  BeyondPrimePowers.Birch.Normalization
  BeyondPrimePowers.Birch.SelectedMatching
  BeyondPrimePowers.Birch.MatchingExchange
  BeyondPrimePowers.Birch.MatchingCompletion
  BeyondPrimePowers.Birch.ComponentLabels
  BeyondPrimePowers.Birch.WindingMatching
  BeyondPrimePowers.Birch.LabelComparison
  BeyondPrimePowers.Birch.LocalDrawing
  BeyondPrimePowers.Birch.LocalTransport
  BeyondPrimePowers.Birch.LocalParity
  BeyondPrimePowers.Birch.GridParity
  BeyondPrimePowers.Birch.DiskMesh
  BeyondPrimePowers.Birch.Exterior
  BeyondPrimePowers.Birch.Corollary12
  BeyondPrimePowers.JoinConnectivity
  BeyondPrimePowers.Section3
  BeyondPrimePowers.Section4
  BeyondPrimePowers.Section5
  BeyondPrimePowers.Section6
)
# The root module contains imports only. Each declaration-bearing module is replayed separately.
printf '%s\n' "${modules[@]}" |
  lake env xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" \
    sh -c 'if [ -n "${LEANCHECKER:-}" ]; then exec "$LEANCHECKER" -v "$1"; fi; BEYOND_PRIME_POWERS_REPLAY_MODULE="$1" lean KernelReplay.lean' _
echo "arXiv:2005.05251 verification passed."
