#!/usr/bin/env bash
# Build the paper package (and the packages it requires), check the axioms of the paper's results,
# and replay the paper's own modules and the library modules of the bounds of Blagojević, Frick,
# Haase and Ziegler through Lean's kernel. The library it builds on (../../lib) is checked by its
# own script, ../../lib/scripts/verify.sh (../../scripts/verify-all.sh runs both).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
echo "Build"
lake --wfail build RamosCounterexamples
echo "Declarations and transitive axioms"
lake env lean -DwarningAsError=true Audit.lean
echo "Replaying the paper's modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `RamosCounterexamples` only re-exports imports and has no declarations of its own, so it is
# skipped.
lake env bash -euo pipefail -c '
  find RamosCounterexamples -type f -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | LC_ALL=C sort |
    xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
'
echo "Replaying the library modules behind Corollary 5.1's lower bounds through Lean's kernel"
# The bounds of Blagojević, Frick, Haase and Ziegler: the D₄ obstruction (`Index/Dihedral`), the
# reference maps on the moment curve (`MassPartition/MomentCurve`), the degree calculus they use,
# and the equipartition theorems (`MassPartition/TwoHyperplanes`).
lake env bash -euo pipefail -c '
  { (cd ../../lib && find TopComb/Index/Dihedral TopComb/MassPartition/MomentCurve -type f \
      -name "*.lean")
    echo TopComb/Obstruction/DegreeCalculus.lean
    echo TopComb/MassPartition/TwoHyperplanes.lean
  } | sed -e "s/\.lean$//" -e "s|/|.|g" | LC_ALL=C sort |
    xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
'
echo "Paper verification passed."
