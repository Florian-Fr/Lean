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
lake build ThickeningsOrbitopes
echo "Declarations and transitive axioms"
lake env lean -DwarningAsError=true Audit.lean
echo "Replaying the paper's modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `ThickeningsOrbitopes` only re-exports imports and has no declarations of its own, so it is
# skipped.
lake env bash -eu -c '
  find ThickeningsOrbitopes -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
'
# Library modules for Theorems 1–3: compactness for convex combinations, zeros of odd maps in
# small simplices of Vietoris–Rips complexes, and orthogonal circle samples.
borsuk_ulam_modules=(
  TopComb.Convex.LimitCombination
  TopComb.Rips.ConvexZero
  TopComb.Rips.OrthogonalCircles
)
lake --wfail build "${borsuk_ulam_modules[@]/#/+}"
echo "Library declarations and transitive axioms (Theorems 1–3)"
lake env lean -DwarningAsError=true ../../lib/Audit/ThickeningsBorsukUlam.lean
echo "Replaying the library modules of Theorems 1–3 through Lean's kernel"
printf '%s\n' "${borsuk_ulam_modules[@]}" |
  lake env xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
# Library modules for Section 5: linear homotopies in metric thickenings and compact sets of
# laws with a bounded number of atoms.
thickening_maps_modules=(
  TopComb.MetricThickening.LinearHomotopy
  TopComb.MetricThickening.FewAtoms
)
lake --wfail build "${thickening_maps_modules[@]/#/+}"
echo "Library declarations and transitive axioms (Section 5)"
lake env lean -DwarningAsError=true ../../lib/Audit/ThickeningsLinearHomotopy.lean
echo "Replaying the library modules of Section 5 through Lean's kernel"
printf '%s\n' "${thickening_maps_modules[@]}" |
  lake env xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
echo "Paper verification passed."
