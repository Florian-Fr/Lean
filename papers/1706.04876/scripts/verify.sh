#!/usr/bin/env bash
# Build the paper package (and the packages it requires), check the axioms of the paper's results,
# and replay the paper's own modules and the library modules written for it through Lean's kernel.
# The rest of the library (../../lib) is checked by its own script, ../../lib/scripts/verify.sh
# (../../scripts/verify-all.sh runs both).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build MetricReconstruction
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true AuditKarcherEnergy.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true AuditKarcher.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true AuditKarcherRiemannian.lean
echo "Replaying the paper's modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `MetricReconstruction` only re-exports imports and has no declarations of its own, so it is
# skipped.
lake env bash -eu -c '
  find MetricReconstruction -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
# Library modules for metric thickenings of simplicial complexes, `r`-thickenings, the gluing
# along a correspondence, the barycentric map from weak realizations, moving mass between two
# points, the spherical mean with the small-scale homotopy type of spheres, homeomorphisms of
# joins, and the join of two spheres.
shared_modules=(
  TopComb.GromovHausdorff.Gluing
  TopComb.GromovHausdorff.RThickening
  TopComb.Cohomology.DualityDirectedUnion
  TopComb.Cohomology.DualityCochainSupports
  TopComb.Cohomology.DualityMayerVietorisChains
  TopComb.Cohomology.DualitySmallChains
  TopComb.Cohomology.SimplicialRelativeCap
  TopComb.Cohomology.SimplicialRelativeCapExcision
  TopComb.Homotopy.SphereFibrationProjection
  TopComb.Cohomology.CapBoundarySupports
  TopComb.Cohomology.CapDualitySupports
  TopComb.Cohomology.ComplementMayerVietorisCochains
  TopComb.Cohomology.RelativeChainRestriction
  TopComb.Cohomology.SingularComplementPairComparison
  TopComb.Cohomology.SingularComplementSplit
  TopComb.Cohomology.SingularComplementRepresentative
  TopComb.Cohomology.RelativeExcisionChains
  TopComb.Cohomology.CapMayerVietorisChains
  TopComb.Cohomology.CapOnChainLift
  TopComb.Cohomology.CapSplitRepresentative
  TopComb.Cohomology.CapSingularCover
  TopComb.Cohomology.DualityCoverRepresentative
  TopComb.Cohomology.DualitySmallOverlap
  TopComb.Cohomology.CapCoverComparison
  TopComb.Cohomology.CapDualityMayerVietoris
  TopComb.Cohomology.CapDualityMayerVietorisGlobal
  TopComb.Cohomology.CapDualityConvexChart
  TopComb.Cohomology.CapDualityOpenCover
  TopComb.Cohomology.DualityOpenUnion
  TopComb.Cohomology.MayerVietorisDirected
  TopComb.Cohomology.PoincareDuality
  TopComb.Cohomology.CompactSupportBoundaryExcision
  TopComb.GroupTheory.DeterminantCocycle
  TopComb.GroupTheory.InflationTwo
  TopComb.GroupTheory.CentralExtensionCohomology
  TopComb.Cohomology.DualityOverlapChains
  TopComb.Cohomology.SmallPairExcision
  TopComb.Convex.CATZero
  TopComb.MetricThickening.Complex
  TopComb.MetricThickening.Mass
  TopComb.MetricThickening.RealizationComplex
  TopComb.MetricThickening.WeightMoves
  TopComb.MetricThickening.SphereMean
  TopComb.MetricThickening.SphereSmall
  TopComb.Riemannian.KarcherMidpoint
  TopComb.Riemannian.KarcherComparison
  TopComb.Spaces.QuotientJoinTopology
  TopComb.Spaces.SphereJoin
)
lake --wfail build "${shared_modules[@]/#/+}"
echo "Shared declarations and transitive axioms (ThickeningComplex audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/ThickeningComplex.lean
echo "Shared declarations and transitive axioms (GromovHausdorffGluing audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/GromovHausdorffGluing.lean
echo "Shared declarations and transitive axioms (ThickeningWeightMoves audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/ThickeningWeightMoves.lean
echo "Shared declarations and transitive axioms (SphereSmall audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/SphereSmall.lean
echo "Shared declarations and transitive axioms (SphereJoin audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/SphereJoin.lean
echo "Shared declarations and transitive axioms (KarcherComparison audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/KarcherComparison.lean
echo "Shared declarations and transitive axioms (SimplicialRelativeCap audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/SimplicialRelativeCap.lean
echo "Shared declarations and transitive axioms (CapDualitySupports audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/CapDualitySupports.lean
echo "Shared declarations and transitive axioms (ComplementMayerVietorisCochains audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/ComplementMayerVietorisCochains.lean
echo "Shared declarations and transitive axioms (RelativeChainRestriction audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/RelativeChainRestriction.lean
echo "Shared declarations and transitive axioms (SingularComplementPairComparison audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/SingularComplementPairComparison.lean
echo "Shared declarations and transitive axioms (DualityOverlapChains audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/DualityOverlapChains.lean
echo "Shared declarations and transitive axioms (CapOnChainLift audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/CapOnChainLift.lean
echo "Shared declarations and transitive axioms (SingularComplementRepresentative audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/SingularComplementRepresentative.lean
echo "Shared declarations and transitive axioms (CapCoverComparison audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/CapCoverComparison.lean
echo "Shared declarations and transitive axioms (DeterminantCocycle audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/DeterminantCocycle.lean
echo "Shared declarations and transitive axioms (CapDualityMayerVietoris audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/CapDualityMayerVietoris.lean
echo "Shared declarations and transitive axioms (CapDualityConvexChart audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/CapDualityConvexChart.lean
echo "Shared declarations and transitive axioms (CapDualityOpenCover audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/CapDualityOpenCover.lean
echo "Shared declarations and transitive axioms (DualityOpenUnion audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/DualityOpenUnion.lean
echo "Shared declarations and transitive axioms (PoincareDuality audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/PoincareDuality.lean
echo "Shared declarations and transitive axioms (CentralExtensionCohomology audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/CentralExtensionCohomology.lean
echo "Shared declarations and transitive axioms (CATZero audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/CATZero.lean
echo "Shared declarations and transitive axioms (DualityCochainSupports audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/DualityCochainSupports.lean
echo "Shared declarations and transitive axioms (DualityDirectedUnion audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/DualityDirectedUnion.lean
echo "Shared declarations and transitive axioms (DualityMayerVietorisChains audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/DualityMayerVietorisChains.lean
echo "Shared declarations and transitive axioms (DualitySmallChains audit)"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/DualitySmallChains.lean
echo "Replaying the shared modules through Lean's kernel"
printf '%s\n' "${shared_modules[@]}" |
  lake env xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
echo "Paper verification passed."
