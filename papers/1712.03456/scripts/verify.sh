#!/usr/bin/env bash
# Build the package, audit the transitive axioms, and replay through Lean's kernel the modules of
# this paper: seven in the package, six library modules on Kneser hypergraphs and the ten vendored
# PaperLib modules of Schrijver's theorem.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
# The library audit also checks the other Kneser modules of the library (arXiv:1607.01003,
# arXiv:1710.09434).
lake build ErdosKneser TopComb.Kneser.Greedy TopComb.Kneser.Sarkaria TopComb.Kneser.Hypergraph \
  TopComb.Kneser.AlmostBounds TopComb.Kneser.StableBounds TopComb.Kneser.StableProduct \
  TopComb.Kneser.CompleteBox TopComb.Kneser.SphereTransfer TopComb.Tverberg.HellMatching \
  TopComb.Kneser.KrizWidth TopComb.Kneser.StableConjecture TopComb.Kneser.SchrijverCritical \
  TopComb.Kneser.SphereKneser
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/Kneser.lean
echo "Replaying the paper's modules through Lean's kernel"
# One process per module, to limit peak memory. The root module `ErdosKneser` only re-exports
# imports and has no declarations of its own, so it is skipped.
modules=(
  PaperLib.Combinatorics.SetFamily.ErdosKoRado
  PaperLib.Combinatorics.SimpleGraph.Kneser
  PaperLib.Topology.BorsukUlam.AntipodalSphere
  PaperLib.Topology.BorsukUlam.KuhnParity
  PaperLib.Topology.BorsukUlam.WindingDegree
  PaperLib.Topology.BorsukUlam.SphereCap
  PaperLib.Topology.BorsukUlam.SphereLabeling
  PaperLib.Topology.BorsukUlam.OctahedralTucker
  PaperLib.Combinatorics.SimpleGraph.Schrijver.Defs
  PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic
  TopComb.Kneser.Stable
  TopComb.Kneser.Stretched
  TopComb.Kneser.Defect
  TopComb.Kneser.Transversal
  TopComb.Kneser.AFL
  TopComb.Kneser.Schrijver
  ErdosKneser.Defs
  ErdosKneser.Section2
  ErdosKneser.Reduction
  ErdosKneser.Section3
  ErdosKneser.Section4
  ErdosKneser.Section5
  ErdosKneser.Section6
)
for module in "${modules[@]}"; do
  if [[ -n "${LEANCHECKER:-}" ]]; then
    lake env "$LEANCHECKER" -v "$module"
  else
    EK_REPLAY_MODULE="$module" lake env lean KernelReplay.lean
  fi
done
echo "arXiv:1712.03456 verification passed."
