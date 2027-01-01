#!/usr/bin/env bash
# Build the package with warnings as errors, audit the transitive axioms of the paper's results
# and of the library modules written for it, and replay through Lean's kernel every module of
# the package and its listed dependencies. Writes no tracked file.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build QuantifyingDiscontinuity
echo "Paper declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true Audit.lean
echo "Shared declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/Discontinuity.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/AKSDeletedProduct.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/ProjectiveConf.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/TopObstruction.lean
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/HWM0.lean
echo "Replaying the paper and shared modules through Lean's kernel"
# One process per module. The root `QuantifyingDiscontinuity` contains imports only and is
# skipped; every declaration-bearing module of the package is found below.
{
  printf '%s\n' \
    TopComb.Discontinuity.AngularSphere \
    TopComb.Discontinuity.SphericalJung \
    TopComb.Discontinuity.Approximation \
    TopComb.Discontinuity.SphereMap \
    TopComb.Discontinuity.Normalization \
    TopComb.Tverberg.DeletedProduct \
    TopComb.MetricThickening.Barycenter \
    TopComb.Spaces.Staircase \
    TopComb.Spaces.StaircaseAction \
    TopComb.AKS.DeletedProduct \
    TopComb.Basic.PGroupFixed \
    TopComb.TopObstruction.Defs \
    TopComb.TopObstruction.Cochain \
    TopComb.TopObstruction.Homogeneous \
    TopComb.TopObstruction.Facet \
    TopComb.TopObstruction.Chart \
    TopComb.TopObstruction.Hopf \
    TopComb.TopObstruction.Extension \
    TopComb.TopObstruction.Generic \
    TopComb.TopObstruction.Primary \
    TopComb.TopObstruction.Alternating \
    TopComb.TopObstruction.Bubble \
    TopComb.TopObstruction.BubbleDegree \
    TopComb.TopObstruction.Cancel \
    TopComb.TopObstruction.Ozaydin \
    TopComb.AKS.Ozaydin \
    TopComb.Rips.Critical.OddSelector \
    TopComb.Rips.Critical.ModulusSharp \
    TopComb.Cohomology.Flags.RealCut \
    TopComb.Cohomology.ThomLine \
    TopComb.ProjectiveConf.Flag \
    TopComb.ProjectiveConf.CircleBundle \
    TopComb.ProjectiveConf.Height \
    MetricReconstruction.Theorem54General \
    MetricReconstruction.CriticalConnectivity \
    TopComb.HW.Statement
  find QuantifyingDiscontinuity -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort
} |
  lake env xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" \
    sh -c 'if [ -n "${LEANCHECKER:-}" ]; then exec "$LEANCHECKER" -v "$1"; fi; DISCONTINUITY_REPLAY_MODULE="$1" lean KernelReplay.lean' _
echo "arXiv:2511.07636 verification passed."
