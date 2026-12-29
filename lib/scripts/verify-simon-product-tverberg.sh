#!/usr/bin/env bash
# Build, audit and replay the Simon product-Tverberg modules.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
modules=(
  TopComb.SimonProductTverberg.Basic
  TopComb.SimonProductTverberg.Dimensions
  TopComb.SimonProductTverberg.Constraints
  TopComb.SimonProductTverberg.Polytopes
  TopComb.SimonProductTverberg.TensorHull
  TopComb.SimonProductTverberg.Blocks
  TopComb.SimonProductTverberg.Auxiliary
  TopComb.SimonProductTverberg.GroupedConsequences
  TopComb.SimonProductTverberg.PrimeBlocks
  TopComb.SimonProductTverberg.OddCoefficients
  TopComb.SimonProductTverberg.OddTwoCoefficients
  TopComb.SimonProductTverberg.OddObstruction
  TopComb.SimonProductTverberg.PrimeClasses
  TopComb.SimonProductTverberg.PrimeCriterion
  TopComb.SimonProductTverberg.OddMain
  TopComb.SimonProductTverberg.OddDimensions
  TopComb.SimonProductTverberg.OddConsequences
  TopComb.SimonProductTverberg.OddBalancedCoefficients
  TopComb.SimonProductTverberg.BalancedConsequences
  TopComb.SimonProductTverberg.SmallPolytopes
  TopComb.SimonProductTverberg.OddConstraints
  TopComb.SimonProductTverberg.OddSmallConsequences
  TopComb.SimonProductTverberg.DihedralScope
)
echo "Toolchain"
lake env lean --version
lake --wfail build "${modules[@]}"
echo "Declarations and transitive axioms"
lake env lean -DautoImplicit=false -Dwarn.sorry=true -DwarningAsError=true Audit/SimonProductTverberg.lean
echo "Replaying the new modules through Lean's kernel"
printf '%s\n' "${modules[@]}" | lake env bash -eu scripts/replay-modules.sh
echo "Simon product-Tverberg verification passed."
