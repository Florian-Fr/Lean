#!/usr/bin/env bash
# Build the paper package (and the packages it requires), check the axioms of the paper's results,
# and replay the paper's own modules through Lean's kernel. The library it builds on (../../lib) is
# checked by its own script, ../../lib/scripts/verify.sh (../../scripts/verify-all.sh runs both).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build StiefelBU
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Replaying the paper's modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `StiefelBU` only re-exports imports and has no declarations of its own, so it is skipped.
lake env bash -eu -c '
  find StiefelBU -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
# Library modules for the paper's results: the Ramos parity, the equivariant extension on Stiefel
# manifolds, hemisphere coordinates and the degree parity, local indices, equivariant avoidance,
# the radial collar, the reference map and the degree/coefficient comparison, the boundary degree
# on compact manifolds with boundary, sphere orientations and regular level sets.
lib_modules=(
  TopComb.Index.BoundaryDegree
  TopComb.Index.Hyperoctahedral.Avoid
  TopComb.Index.Hyperoctahedral.Collar
  TopComb.Index.Products.Ramos
  TopComb.Index.Products.RamosDegree.Avoid
  TopComb.Index.Products.RamosDegree.Basic
  TopComb.Index.Products.RamosDegree.Chart
  TopComb.Index.Products.RamosDegree.Invariant
  TopComb.Index.Products.RamosDegreeComparison
  TopComb.Index.Products.RamosInvariance
  TopComb.Index.Products.RamosReference
  TopComb.Index.Products.RamosReferenceDegree
  TopComb.Index.Products.RamosReferenceRegular
  TopComb.Index.Products.SphereStrata
  TopComb.Index.Products.StiefelExtension
  TopComb.Index.SphereDegree
  TopComb.Manifold.RegularLevel
  TopComb.Obstruction.LocalIndex
  TopComb.Obstruction.RadialCollar
)
lake --wfail build "${lib_modules[@]/#/+}"
echo "Library declarations and transitive axioms"
for audit in BoundaryDegree Ramos RamosDegree RegularLevel; do
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true "../../lib/Audit/$audit.lean"
done
echo "Replaying the library modules through Lean's kernel"
printf '%s\n' "${lib_modules[@]}" |
  lake env xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
echo "Paper verification passed."
