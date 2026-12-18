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
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env lean -DautoImplicit=false -DwarningAsError=true AuditKarcherEnergy.lean
lake env lean -DautoImplicit=false -DwarningAsError=true AuditKarcher.lean
lake env lean -DautoImplicit=false -DwarningAsError=true AuditKarcherRiemannian.lean
echo "Replaying the paper's modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `MetricReconstruction` only re-exports imports and has no declarations of its own, so it is
# skipped.
lake env bash -eu -c '
  find MetricReconstruction -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
'
# Library modules for metric thickenings of simplicial complexes, `r`-thickenings, the gluing
# along a correspondence, the barycentric map from weak realizations, moving mass between two
# points, the spherical mean with the small-scale homotopy type of spheres, homeomorphisms of
# joins, and the join of two spheres.
shared_modules=(
  TopComb.GromovHausdorff.Gluing
  TopComb.GromovHausdorff.RThickening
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
lake env lean -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/ThickeningComplex.lean
echo "Shared declarations and transitive axioms (GromovHausdorffGluing audit)"
lake env lean -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/GromovHausdorffGluing.lean
echo "Shared declarations and transitive axioms (ThickeningWeightMoves audit)"
lake env lean -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/ThickeningWeightMoves.lean
echo "Shared declarations and transitive axioms (SphereSmall audit)"
lake env lean -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/SphereSmall.lean
echo "Shared declarations and transitive axioms (SphereJoin audit)"
lake env lean -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/SphereJoin.lean
echo "Shared declarations and transitive axioms (KarcherComparison audit)"
lake env lean -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/KarcherComparison.lean
echo "Replaying the shared modules through Lean's kernel"
printf '%s\n' "${shared_modules[@]}" |
  lake env xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
echo "Paper verification passed."
