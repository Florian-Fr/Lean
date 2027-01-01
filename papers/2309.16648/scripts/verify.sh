#!/usr/bin/env bash
# Build the package with warnings as errors, check the declarations and transitive axioms of the
# paper's results and of the library results it uses, and replay through Lean's kernel the
# modules of this package and the library and vendored PaperLib modules they rely on.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake build HausdorffGH
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/GromovHausdorff.lean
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
  HausdorffGH.Riemannian
  HausdorffGH.FillingRadius
)
for module in "${modules[@]}"; do
  if [[ -n "${LEANCHECKER:-}" ]]; then
    lake env "$LEANCHECKER" -v "$module"
  else
    HGH_REPLAY_MODULE="$module" lake env lean KernelReplay.lean
  fi
done
echo "Functorial nerve lemma: library audit and kernel replay"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/NerveFunctorial.lean
nerve_modules=(
  PaperLib.AlgebraicTopology.SingularHomology.MappingCone
  PaperLib.AlgebraicTopology.FundamentalGroup.Cone
  PaperLib.AlgebraicTopology.FundamentalGroup.MappingCone
  PaperLib.AlgebraicTopology.FundamentalGroup.Suspension
  PaperLib.Topology.Homotopy.CofiberGluing
  PaperLib.AlgebraicTopology.SimplicialComplex.NerveHomotopyColimit
  PaperLib.AlgebraicTopology.SimplicialComplex.HomotopyNerve
  TopComb.Nerve.TwoOutOfThree
  TopComb.Nerve.HomotopyNerveMap
  TopComb.Nerve.Functorial
  TopComb.Nerve.CechHomotopy
  HausdorffGH.NerveLemma
  HausdorffGH.Codistortion
  HausdorffGH.CechHomotopy
)
for module in "${nerve_modules[@]}"; do
  if [[ -n "${LEANCHECKER:-}" ]]; then
    lake env "$LEANCHECKER" -v "$module"
  else
    HGH_REPLAY_MODULE="$module" lake env lean KernelReplay.lean
  fi
done
echo "Riemannian geometry, Section 7 and the flat torus: library audits and kernel replay"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/Riemannian.lean
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/JungModel.lean
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/FlatTorus.lean
riemann_modules=(
  TopComb.Riemannian.Convexity
  TopComb.Riemannian.ConvexContractible
  TopComb.Manifold.FundamentalClassModTwo
  TopComb.GromovHausdorff.FillingRadius
  TopComb.Riemannian.Jung.Circumradius
  TopComb.Riemannian.Jung.Euclidean
  TopComb.Riemannian.Jung.Rauch
  TopComb.Riemannian.Jung.NormalBall
  TopComb.Riemannian.Jung.FirstVariation
  TopComb.Riemannian.Jung.Hinge
  TopComb.Riemannian.Jung.Dekster
  TopComb.Riemannian.Jung.ModelSpace
  TopComb.Riemannian.Jung.ModelHinge
  TopComb.Riemannian.Jung.DeksterModel
  TopComb.Riemannian.Jung.DeksterPos
  HausdorffGH.Jung
  TopComb.Riemannian.FlatTorus
  HausdorffGH.FlatTorus
)
for module in "${riemann_modules[@]}"; do
  if [[ -n "${LEANCHECKER:-}" ]]; then
    lake env "$LEANCHECKER" -v "$module"
  else
    HGH_REPLAY_MODULE="$module" lake env lean KernelReplay.lean
  fi
done
echo "arXiv:2309.16648 verification passed."
