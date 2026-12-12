#!/usr/bin/env bash
# Build the package and its dependencies, audit the statements, and replay the paper's modules.
# Shared library results are checked by ../../lib/scripts/verify.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build TransversalEquipartitions
echo "Declarations and transitive axioms"
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
echo "Replaying the paper's modules through Lean's kernel"
# The root module only re-exports imports and has no declarations of its own.
lake env bash -eu -c '
  find TransversalEquipartitions -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
'
echo "Replaying the library modules of Theorems 4.1, 5.1 and 6.1 through Lean's kernel"
# Theorem 4.1 (Tverberg/MultiRadon), Theorems 5.1 and 6.1 (Tverberg/MultiRadonDihedral, the D4
# theorem of Index/Dihedral and the reference maps of MassPartition/MomentCurve), and the moment
# curve used for the bound of Avis and Ramos (MassPartition/MomentCurve).
lake env bash -eu -c '
  {
    echo TopComb.Tverberg.MultiRadon
    echo TopComb.Tverberg.MultiRadonDihedral
    echo TopComb.Obstruction.DegreeCalculus
    (cd ../../lib && find TopComb/Index/Dihedral TopComb/MassPartition/MomentCurve -name "*.lean" |
      sed -e "s/\.lean$//" -e "s|/|.|g" | sort)
  } | xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
'
echo "Paper verification passed."
