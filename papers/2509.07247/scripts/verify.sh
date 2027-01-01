#!/usr/bin/env bash
# Build the package with warnings as errors, audit the transitive axioms of the paper's results
# and of the library modules written for it, and replay through Lean's kernel the modules of this
# paper (twenty-eight in the package, twenty-four in the library). Writes no tracked file.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build FanCovering
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true AuditSignedClosedSets.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/Crosspolytope.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/MomentRadon.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/LabelingComplex.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/KneserBoxComplex.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/TopologicalHall.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/HalfSpace.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/JoinSphere.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/Staircase.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/AntipodalCoincidence.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/BorsukDegree.lean
echo "Replaying the paper's modules through Lean's kernel"
modules=(
  TopComb.Tverberg.Constraints.Crosspolytope
  TopComb.Index.Crosspolytope
  TopComb.Convex.MomentRadon
  TopComb.Index.LabelingComplex
  TopComb.Index.KneserBoxComplex
  TopComb.Index.CarrierExtension
  TopComb.Index.TopologicalHall
  TopComb.MassPartition.HalfSpace
  TopComb.Simplicial.CSTriangulation
  TopComb.Simplicial.SphereFaces
  PaperLib.Analysis.BrouwerDegree.Borsuk
  TopComb.Index.BorsukDegree
  TopComb.Simplicial.FineSubdivision
  TopComb.Simplicial.Staircase
  TopComb.AntipodalCoincidence.OddDegree
  TopComb.AntipodalCoincidence.SupportSubcomplex
  TopComb.AntipodalCoincidence.Staircase
  TopComb.AntipodalCoincidence.Homotopies
  TopComb.AntipodalCoincidence.Core
  TopComb.AntipodalCoincidence.Theorem
  TopComb.AntipodalCoincidence.FineMap
  TopComb.AntipodalCoincidence.Labeling
  TopComb.AntipodalCoincidence.Reduction
  TopComb.AntipodalCoincidence.Rainbow
  FanCovering.Defs
  FanCovering.Radon
  FanCovering.Main
  FanCovering.Product
  FanCovering.Corollaries
  FanCovering.Examples
  FanCovering.Masses
  FanCovering.Labeling
  FanCovering.LabelingComplex
  FanCovering.Cyclic
  FanCovering.Zigzag
  FanCovering.TopologicalHall
  FanCovering.Komiya
  FanCovering.Triangulation
  FanCovering.Fan
  FanCovering.Colorful
  FanCovering.ColorfulCorollaries
  FanCovering.ColorfulMasses
  FanCovering.ColorfulProduct
  FanCovering.ColorfulProductMasses
  FanCovering.OddLabeling
  FanCovering.LocalChromatic
  FanCovering.Haxell
  FanCovering.SeveralOrders
  FanCovering.SeveralOrdersSharp
  FanCovering.EvenDistribution
  FanCovering.PrescribedBipartition
  FanCovering.SignedClosedSets
)
for module in "${modules[@]}"; do
  if [[ -n "${LEANCHECKER:-}" ]]; then
    lake env "$LEANCHECKER" -v "$module"
  else
    FAN_REPLAY_MODULE="$module" lake env lean KernelReplay.lean
  fi
done
echo "arXiv:2509.07247 verification passed."
