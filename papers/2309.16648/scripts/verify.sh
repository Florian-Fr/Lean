#!/usr/bin/env bash
# Build the package with warnings as errors, check the declarations and transitive axioms of the
# paper's results and of the library results it uses, and replay through Lean's kernel the
# modules of this paper: four in the package, six in the library and the ten vendored PaperLib
# modules they rely on.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build HausdorffGH
echo "Declarations and transitive axioms"
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true ../../lib/Audit/GromovHausdorff.lean
echo "Replaying the modules through Lean's kernel"
modules=(
  PaperLib.Topology.Homotopy.SectionalCategory
  PaperLib.Topology.Homotopy.RelativeTopologicalComplexity
  PaperLib.Topology.Homotopy.HomotopyLimit
  PaperLib.Topology.MetricSpace.Correspondence
  PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
  PaperLib.AlgebraicTopology.PersistentHomology.Interleaving
  PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
  PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
  PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
  PaperLib.AlgebraicTopology.SimplicialComplex.NerveTheorem
  TopComb.GromovHausdorff.Hausdorff
  TopComb.GromovHausdorff.ConvexHull
  TopComb.GromovHausdorff.CechInterleaving
  TopComb.Manifold.OpenSubset
  TopComb.Circle.Arcs
  TopComb.Circle.Homology
  HausdorffGH.Ratio
  HausdorffGH.Circle
  HausdorffGH.Interleaving
  HausdorffGH.Manifold
)
for module in "${modules[@]}"; do
  HGH_REPLAY_MODULE="$module" lake env lean KernelReplay.lean
done
echo "arXiv:2309.16648 verification passed."
