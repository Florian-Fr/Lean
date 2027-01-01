#!/usr/bin/env bash
# Build, audit, and replay the paper and its shared stable-Kneser modules.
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
shared_modules=(
  TopComb.Kneser.Stable
  TopComb.Kneser.Stretched
  TopComb.Kneser.Defect
  TopComb.Kneser.AFL
  TopComb.Kneser.Transversal
  TopComb.Kneser.Schrijver
  TopComb.Kneser.ColorabilityDefect
  TopComb.Kneser.UniformDefect
  TopComb.Kneser.ColorfulStable
  TopComb.Kneser.Restriction
  TopComb.Kneser.DefectRestriction
  TopComb.Kneser.Product
  TopComb.Kneser.StableProduct
  TopComb.Kneser.AlmostDefect
  TopComb.Kneser.AlmostBounds
  TopComb.Kneser.StableBounds
  TopComb.Kneser.Box
  TopComb.Kneser.CompleteBox
  TopComb.Kneser.DeletedJoinConstraint
  TopComb.Kneser.DeletedJoinMap
  TopComb.Kneser.CyclicSphere
  TopComb.Kneser.SphereTransfer
  TopComb.Tverberg.ChessboardGraph
  TopComb.Tverberg.MatchingPartition
  TopComb.Tverberg.HellMatching
  TopComb.Tverberg.GraphConstraint
  TopComb.Tverberg.Engstrom
  TopComb.Tverberg.HellPaths
  TopComb.Tverberg.GraphTverberg
  TopComb.Tverberg.HellCycles
  TopComb.Kneser.StableDefect
  TopComb.Kneser.ThreeStable
)
vendor_modules=(
  PaperLib.Combinatorics.SetFamily.ErdosKoRado
  PaperLib.Combinatorics.SimpleGraph.Kneser
  PaperLib.Combinatorics.SimpleGraph.Schrijver.Defs
  PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic
  PaperLib.Topology.BorsukUlam.AntipodalSphere
  PaperLib.Topology.BorsukUlam.KuhnParity
  PaperLib.Topology.BorsukUlam.OctahedralTucker
  PaperLib.Topology.BorsukUlam.SphereCap
  PaperLib.Topology.BorsukUlam.SphereLabeling
  PaperLib.Topology.BorsukUlam.WindingDegree
)
mapfile -t paper_modules < <(
  find StableKneser -name "*.lean" | sed -e "s/\.lean$//" -e "s|/|.|g" | sort
)
replay_modules=("${paper_modules[@]}" "${volovikov_modules[@]}" "${shared_modules[@]}" "${vendor_modules[@]}")
# The library audit also checks the Kneser modules of arXiv:1607.01003.
audit_modules=(TopComb.Kneser.Greedy TopComb.Kneser.Sarkaria TopComb.Kneser.Hypergraph
  TopComb.Kneser.KrizWidth TopComb.Kneser.StableConjecture TopComb.Kneser.SchrijverCritical
  TopComb.Kneser.SphereKneser)
lake --wfail build StableKneser "${replay_modules[@]/#/+}" "${audit_modules[@]/#/+}"
echo "Paper declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true Audit.lean
echo "Shared declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/Kneser.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/HellCycles.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/VolovikovSphere.lean
echo "Replaying the paper, shared modules, and Schrijver closure through Lean's kernel"
# The root module contains imports only; every declaration-bearing module is replayed separately.
# These targets are leaf modules, so direct replay checks the same modules as the CLI.
printf '%s\n' "${replay_modules[@]}" |
  lake env xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" \
    sh -c 'if [ -n "${LEANCHECKER:-}" ]; then exec "$LEANCHECKER" -v "$1"; fi; STABLE_KNESER_REPLAY_MODULE="$1" lean KernelReplay.lean' _
echo "Paper, shared stable-Kneser modules, and Schrijver closure verification passed."
