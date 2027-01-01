#!/usr/bin/env bash
# Build the paper package (and the packages it requires), check the axioms of the paper's results,
# and replay through Lean's kernel the paper's own modules and the library modules behind
# Sections 2 and 4. The packages it builds on (../1702.07325, ../../lib) are checked by their own
# scripts (../../scripts/verify-all.sh runs all of them).
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
export LAKE_CONFIG="$PWD/../../scripts/lake-cache.toml"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
echo "Toolchain"
lake env lean --version
lake --wfail build FairDivisionKKM
echo "Declarations and transitive axioms"
lake env "${AUDITCHECKER:-lean}" -DwarningAsError=true Audit.lean
echo "Replaying the paper's modules and the library necklace modules through Lean's kernel"
# Use a separate process for each module to limit peak memory. The root module
# `FairDivisionKKM` only re-exports imports and has no declarations of its own, so it is
# skipped.
lake env bash -euo pipefail -c '
  {
    find FairDivisionKKM -name "*.lean" |
      sed -e "s/\.lean$//" -e "s|/|.|g"
    printf "%s\n" \
      TopComb.Necklace.Splitting \
      TopComb.Necklace.Alon \
      TopComb.Necklace.Beads \
      TopComb.Necklace.BeadRounding
  } |
    LC_ALL=C sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Replaying the library modules behind Theorem 2.2 through Lean's kernel"
# The equipartitions of masses (`MassPartition/Masses`, `MassPartition/TestMap`) and the bounds of
# Blagojević, Frick, Haase and Ziegler: the D₄ obstruction (`Index/Dihedral`), the reference maps
# and the lower bound of Avis and Ramos on the moment curve (`MassPartition/MomentCurve`), the
# degree calculus they use, and the equipartition theorems (`MassPartition/TwoHyperplanes`).
lake env bash -euo pipefail -c '
  { (cd ../../lib && find TopComb/Index/Dihedral TopComb/MassPartition/MomentCurve -type f \
      -name "*.lean")
    echo TopComb/Obstruction/DegreeCalculus.lean
    echo TopComb/MassPartition/TestMap.lean
    echo TopComb/MassPartition/TwoHyperplanes.lean
    echo TopComb/MassPartition/Masses.lean
  } | sed -e "s/\.lean$//" -e "s|/|.|g" | LC_ALL=C sort |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Replaying the library modules behind Theorem 2.2 for k = 3 through Lean's kernel"
# The values Δ(2, 3) = 5 and Δ(4, 3) = 10 of arXiv:1509.02959 (`MassPartition/OddEquiparting`): the
# counts of equiparting matrices (`Combinatorics/GrayCode*`) and the degree argument for maps
# equivariant under the hyperoctahedral group (`Index/Hyperoctahedral`); their reference maps are in
# `MassPartition/MomentCurve`, replayed above.
lake env bash -euo pipefail -c '
  { for m in Avoid Cell Collar Count ExistsZero Homotopy Join Reference; do
      echo "TopComb.Index.Hyperoctahedral.$m"
    done
    for m in GrayCode GrayCodeCount GrayCodeEnum GrayCodeTable GrayCodeValues; do
      echo "TopComb.Combinatorics.$m"
    done
    echo TopComb.MassPartition.OddEquiparting
  } | LC_ALL=C sort | xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Replaying the library modules behind Theorem 4.1 through Lean's kernel"
# Pebble families of polytopes (`Polytope/Pebbles`), the polytopal Sperner lemma of De Loera,
# Peterson and Su (`Polytope/Sperner`), and the vertex interpolation it uses.
lake env bash -euo pipefail -c '
  printf "%s\n" TopComb.FairDivision.Interpolation TopComb.Polytope.Pebbles \
      TopComb.Polytope.Sperner |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Replaying the library modules of Section 4 through Lean's kernel"
# The library modules on pseudomanifolds that the results of Section 4 use; the rest of the
# library is replayed by ../../lib/scripts/verify.sh.
lake env bash -euo pipefail -c '
  printf "%s\n" \
    TopComb.Combinatorics.Pseudomanifold.Barycentric \
    TopComb.Combinatorics.Pseudomanifold.Basic \
    TopComb.Combinatorics.Pseudomanifold.Carried \
    TopComb.Combinatorics.Pseudomanifold.KKM \
    TopComb.Combinatorics.Pseudomanifold.PathFollowing \
    TopComb.Combinatorics.Pseudomanifold.Stacking \
    TopComb.Combinatorics.Pseudomanifold.Rainbow |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Replaying the library modules behind Theorems 4.2 and 4.4 through Lean's kernel"
# Combinatorial spheres as pseudomanifolds and their subdivisions of the boundary of a simplex,
# triangulations and boundary complexes of simplicial polytopes, the boundary complex as a
# combinatorial sphere and the rainbow facet bounds, with the vendored PaperLib modules on
# combinatorial spheres (Bruggesser–Mani, biased derived subdivisions, links, Newman's theorem)
# that they import.
lake env bash -euo pipefail -c '
  printf "%s\n" \
    TopComb.Combinatorics.Pseudomanifold.Sphere \
    TopComb.Combinatorics.Pseudomanifold.Subdivision \
    TopComb.Polytope.Triangulation \
    TopComb.Polytope.BoundaryComplex \
    TopComb.Polytope.BoundarySphere \
    TopComb.Polytope.RainbowFacets \
    PaperLib.AlgebraicTopology.SimplicialComplex.BiasedDerived \
    PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere \
    PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.DehnSommerville \
    PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.GenCollar \
    PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.ManifoldSimplex \
    PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.NewmanBall \
    PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.PillowShelling \
    PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.SideCollar \
    PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.SphereComplement \
    PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarComm \
    PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarGluing \
    PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarShelling \
    PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective \
    PaperLib.AlgebraicTopology.SimplicialComplex.PolytopeBarycentric \
    PaperLib.AlgebraicTopology.SimplicialComplex.PolytopeFaceGeometry \
    PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere \
    PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.CombinatorialBoundary \
    PaperLib.Order.Interval.Intermediate \
    PaperLib.Order.Interval.ShellablePoset \
    PaperLib.Order.SpecialMatching.Basic |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
'
echo "Paper verification passed."
