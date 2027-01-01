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
lake env "${AUDITCHECKER:-lean}" -DautoImplicit=false -DwarningAsError=true Audit.lean
echo "Shared degree declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/EquivHopf.lean
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/ProductDegree.lean
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true ../../lib/Audit/StandardDegree.lean
echo "Replaying the paper's modules through Lean's kernel"
# The root module only re-exports imports and has no declarations of its own.
lake env bash -eu -c '
  find TransversalEquipartitions -name "*.lean" |
    sed -e "s/\.lean$//" -e "s|/|.|g" | sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Replaying the shared modules of Theorems 4.1, 5.1, 6.1, 6.4 and Propositions 6.5–6.7"
# Theorem 4.1 (Tverberg/MultiRadon), Theorems 5.1 and 6.1 (Tverberg/MultiRadonDihedral, the D4
# theorem of Index/Dihedral and the reference maps of MassPartition/MomentCurve), Proposition 6.5
# (the relative degree argument and the count over the top cells in Index/Dihedral: Theta0,
# JoinCount, OddOrbits), and the moment curve used for the bound of Avis and Ramos
# (MassPartition/MomentCurve). Propositions 6.6 and 6.7 also use equivariant smoothing and
# perturbation (Index/Dihedral) and the regular fiber and cobordism lemmas below.
# Theorem 6.4 specializes the regular cone CW structure from arXiv:1509.02959.
mapfile -t replay_library_modules < <(
  {
    echo TopComb.Tverberg.MultiRadon
    echo TopComb.Tverberg.MultiRadonDihedral
    echo TopComb.Obstruction.DegreeCalculus
    echo TopComb.Index.EquivHopf.Cylinder
    echo TopComb.Index.EquivHopf.Spheres
    echo TopComb.Index.Products.RamosDegree.Chart
    echo TopComb.Index.Products.RamosDegree.Basic
    echo TopComb.Index.Products.RamosDegree.Avoid
    echo TopComb.Index.Products.RamosInvariance
    echo TopComb.Index.Products.RamosDegree.Invariant
    echo TopComb.Index.ProductDegree
    echo TopComb.Index.DegreeExcision
    echo TopComb.MassPartition.WkDegree
    echo TopComb.Manifold.RegularFiber
    echo TopComb.Manifold.RegularZeroCobordism
    echo TopComb.CW.ConeCell
    echo TopComb.CW.ConeComplex
    echo HyperplaneEOT.StrataBasic
    echo HyperplaneEOT.StrataCones
    echo HyperplaneEOT.StrataModel
    echo HyperplaneEOT.StrataCW
    echo HyperplaneEOT.StrataStatements
    (cd ../../lib && find TopComb/Index/Dihedral TopComb/MassPartition/MomentCurve -name "*.lean" |
      sed -e "s/\.lean$//" -e "s|/|.|g" | sort)
  }
)
# Some of these library modules sit outside the paper's import closure.
lake --wfail build "${replay_library_modules[@]/#/+}"
printf '%s\n' "${replay_library_modules[@]}" |
  lake env bash -eu -c 'xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v'
echo "Replaying the library modules of Theorem 1.4(v)-(vi) through Lean's kernel"
# The values Δ(2, 3) = 5 and Δ(4, 3) = 10 for masses of arXiv:1509.02959
# (MassPartition/OddEquiparting, with Masses and TestMap): the counts of equiparting matrices
# (Combinatorics/GrayCode*) and the degree argument for maps equivariant under the hyperoctahedral
# group (Index/Hyperoctahedral); their reference maps are in MassPartition/MomentCurve, replayed
# above.
lake env bash -eu -c '
  {
    echo TopComb.MassPartition.Masses
    echo TopComb.MassPartition.TestMap
    echo TopComb.MassPartition.OddEquiparting
    for m in Avoid Cell Collar Count ExistsZero Homotopy Join Reference; do
      echo "TopComb.Index.Hyperoctahedral.$m"
    done
    for m in GrayCode GrayCodeCount GrayCodeEnum GrayCodeTable GrayCodeValues; do
      echo "TopComb.Combinatorics.$m"
    done
  } | xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Paper verification passed."
