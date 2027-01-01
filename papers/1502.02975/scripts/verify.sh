#!/usr/bin/env bash
# Build the paper package (and the packages it requires), check the axioms of the paper's results,
# and replay the paper's own modules through Lean's kernel. The library it builds on (../../lib) is
# checked by its own script, ../../lib/scripts/verify.sh (../../scripts/verify-all.sh runs both).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
# Replay each module in its own process. Use the same concurrency limit as for paper modules.
replay_library_modules() {
  printf '%s\n' "$@" | lake env xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
}
echo "Toolchain"
lake env lean --version
lake build GHRTopology
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Replaying the paper's modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `GHRTopology` only re-exports imports and has no declarations of its own, so it is
# skipped.
lake env bash -eu -c '
  find GHRTopology -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Library modules for this package (W_k scheme, reductions, equivariant extension, bisectors)"
# Build the library modules of this package, run their audit and replay them through the kernel
# (the whole library is checked by ../../lib/scripts/verify.sh).
(
  cd ../../lib
  export LAKE_CONFIG="$PWD/../scripts/lake-cache.toml"
  scheme_modules=(TopComb.Basic.AverageGroup TopComb.MassPartition.Reductions
    TopComb.MassPartition.Scheme TopComb.MassPartition.Bisector)
  lake build "${scheme_modules[@]}"
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit/MassPartitionScheme.lean
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit/Bisector.lean
  replay_library_modules "${scheme_modules[@]}"
)
# Library modules for Lemmas 5.2 and 5.6: build, audit and replay.
echo "Library modules for this package (degrees on products of spheres, standard configuration)"
degree_modules=(TopComb.Index.SphereDegree TopComb.Index.BoundaryDegree
  TopComb.Index.BallSphereDegree TopComb.Index.OrientationCalculus TopComb.Index.BallSphereCharts
  TopComb.MassPartition.MomentCurve.Standard TopComb.MassPartition.MomentCurve.StandardDegree)
lake build "${degree_modules[@]}"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/SphereDegree.lean
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/BoundaryDegree.lean
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/StandardDegree.lean
replay_library_modules "${degree_modules[@]}"
# Library modules for Theorem 5.3 and Corollary 5.4: build, audit and replay.
echo "Library modules for this package (Kushkuley-Balanov for products of spheres, W_k degrees)"
kb_modules=(TopComb.Homotopy.Backport.Cylinder TopComb.Index.EquivHopf.Orbits
  TopComb.Index.EquivHopf.Cylinder TopComb.Index.EquivHopf.Regular TopComb.Index.EquivHopf.Perturb
  TopComb.Index.EquivHopf.Spheres TopComb.MassPartition.WkDegree)
lake build "${kb_modules[@]}"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/EquivHopf.lean
replay_library_modules "${kb_modules[@]}"
# Library modules for Lemma 6.4, Theorems 6.3 and 6.1 and Corollary 6.2: build, audit and replay.
echo "Library modules for this package (orbit complexes, obstruction theory, cohomology of Z_{d,k})"
sec6_modules=(TopComb.Smith.TopVanishing TopComb.TopObstruction.Cohomological
  TopComb.MassPartition.FreeMaps TopComb.MassPartition.SpineHomology
  TopComb.Smith.AllCoefficients TopComb.TopObstruction.AllCoefficients
  TopComb.TopObstruction.Rim TopComb.TopObstruction.Layer TopComb.TopObstruction.Horn
  TopComb.TopObstruction.Glue TopComb.TopObstruction.Difference TopComb.TopObstruction.Hurewicz
  TopComb.TopObstruction.BoundaryCycle TopComb.TopObstruction.BoundaryClass
  TopComb.TopObstruction.RestrictStep TopComb.TopObstruction.HigherStep TopComb.TopObstruction.Higher
  TopComb.Cohomology.OpenComplement TopComb.MassPartition.DiagonalNerve
  TopComb.MassPartition.DiagonalNeighborhood TopComb.MassPartition.FreeVanishing
  TopComb.MassPartition.FreeCohomology TopComb.MassPartition.TangentTuples
  TopComb.MassPartition.FreeNonvanishing TopComb.MassPartition.FreeMapsHigher)
sec6_audits=(SmithTopVanishing TopObstructionCohomological MassPartitionCubeTriangulation
  MassPartitionSpineHomology SmithAllCoefficients TopObstructionAllCoefficients
  TopObstructionGlue TopObstructionHurewicz BoundaryCycle BoundaryClass TopObstructionRestrictStep
  TopObstructionHigherStep TopObstructionHigher OpenComplement NerveSignedPartition
  DiagonalNeighborhood FreeVanishing FreeCohomology FreeNonvanishing FreeMapsHigher)
lake build "${sec6_modules[@]}"
lake env bash -eu -c '
  for audit in "$@"; do
    lean -DwarningAsError=true "../../lib/Audit/$audit.lean"
  done
' bash "${sec6_audits[@]}"
replay_library_modules "${sec6_modules[@]}"
echo "Paper verification passed."
