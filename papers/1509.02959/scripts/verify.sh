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
lake build HyperplaneEOT
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Replaying the paper's modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `HyperplaneEOT` only re-exports imports and has no declarations of its own, so it is skipped.
lake env bash -eu -c '
  find HyperplaneEOT -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
# Library modules for the paper's results: the CW complexes of partitions into cones with their
# oriented chains and obstruction cochains, the relative equivariant obstruction theory of
# Section 2.6, Gray codes and their counts, the sign regions and zero counts of the moment curve,
# the reference maps, and the degree argument for maps of joins equivariant under the
# hyperoctahedral group.
lib_modules=(
  TopComb.CW.ConeCell
  TopComb.CW.ConeChains
  TopComb.CW.ConeComplex
  TopComb.CW.ConeObstruction
  TopComb.Combinatorics.GrayCode
  TopComb.Combinatorics.GrayCodeCanonical
  TopComb.Combinatorics.GrayCodeCount
  TopComb.Combinatorics.GrayCodeEnum
  TopComb.Combinatorics.GrayCodeFour
  TopComb.Combinatorics.GrayCodeTable
  TopComb.Combinatorics.GrayCodeValues
  TopComb.GCW.FreeExtension
  TopComb.GCW.Obstruction
  TopComb.GCW.ObstructionDifference
  TopComb.GCW.ObstructionExtension
  TopComb.GCW.RelSubcomplex
  TopComb.Index.Hyperoctahedral.Avoid
  TopComb.Index.Hyperoctahedral.Cell
  TopComb.Index.Hyperoctahedral.Collar
  TopComb.Index.Hyperoctahedral.Count
  TopComb.Index.Hyperoctahedral.ExistsZero
  TopComb.Index.Hyperoctahedral.Homotopy
  TopComb.Index.Hyperoctahedral.Join
  TopComb.Index.Hyperoctahedral.Reference
  TopComb.Index.Hyperoctahedral.TargetSigns
  TopComb.MassPartition.MomentCurve.GrayCount
  TopComb.MassPartition.MomentCurve.GrayZeros
  TopComb.MassPartition.MomentCurve.PolyCurve
  TopComb.MassPartition.MomentCurve.ReferenceK
  TopComb.MassPartition.MomentCurve.ReferenceKBasic
  TopComb.MassPartition.MomentCurve.ReferenceKCount
  TopComb.MassPartition.MomentCurve.ReferenceKGeneric
  TopComb.MassPartition.MomentCurve.ReferenceKLocal
  TopComb.MassPartition.MomentCurve.SignRegions
  TopComb.MassPartition.OddEquiparting
)
lake --wfail build "${lib_modules[@]/#/+}"
echo "Library declarations and transitive axioms"
for audit in ConeChains ConeComplex GCWObstructionClass GrayCode GrayCount Hyperoctahedral \
    ReferenceK; do
  lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true "../../lib/Audit/$audit.lean"
done
echo "Replaying the library modules through Lean's kernel"
printf '%s\n' "${lib_modules[@]}" |
  lake env xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
echo "Paper verification passed."
