#!/usr/bin/env bash
# Build the package with warnings as errors, audit the transitive axioms of the paper's results
# and of the library modules written for it, and replay through Lean's kernel the modules of this
# paper (twelve in the package, seven in the library). Writes no tracked file.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build FanCovering
echo "Declarations and transitive axioms"
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env lean -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/Crosspolytope.lean
lake env lean -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/MomentRadon.lean
lake env lean -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/LabelingComplex.lean
lake env lean -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/TopologicalHall.lean
lake env lean -DautoImplicit=false -DwarningAsError=true ../../lib/Audit/HalfSpace.lean
echo "Replaying the paper's modules through Lean's kernel"
modules=(
  TopComb.Tverberg.Constraints.Crosspolytope
  TopComb.Index.Crosspolytope
  TopComb.Convex.MomentRadon
  TopComb.Index.LabelingComplex
  TopComb.Index.CarrierExtension
  TopComb.Index.TopologicalHall
  TopComb.MassPartition.HalfSpace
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
  FanCovering.TopologicalHall
  FanCovering.Komiya
)
for module in "${modules[@]}"; do
  FAN_REPLAY_MODULE="$module" lake env lean KernelReplay.lean
done
echo "arXiv:2509.07247 verification passed."
