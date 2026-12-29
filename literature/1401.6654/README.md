# On Helly’s theorem in geodesic spaces

Sergei Ivanov, *On Helly’s theorem in geodesic spaces*, arXiv (2014).

Source: arXiv:1401.6654 — https://arxiv.org/abs/1401.6654

Formalized in this collection; the authors of the paper were not involved.

Helly’s theorem holds for convex sets in uniquely geodesic spaces of finite compact topological
dimension, for example in CAT(0) spaces. The convex sets need not be open or closed. The proof is
topological and uses only that nonempty convex sets are contractible. Theorem 1.1, Lemma 2.1,
Proposition 2.2, the remark on proper spaces in the introduction, and the case of CAT(0) spaces.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.OverlapHelly.nonempty_iInter_of_isGeodConvex` | proved | In a uniquely geodesic space whose compact subsets have covering dimension at most n, finitely many convex sets have a common point if every n + 1 or fewer of them have one. |
| Theorem 1.1 for CAT(0) spaces | `TopComb.OverlapHelly.nonempty_iInter_of_isGeodConvex_of_catZero` | proved | The theorem holds in every CAT(0) space whose compact subsets have covering dimension at most n; completeness and local compactness are not assumed. |
| Theorem 1.1 for proper spaces | `TopComb.OverlapHelly.nonempty_iInter_of_isGeodConvex_of_properSpace` | proved | In a proper space with unique segments the theorem holds without a condition on the continuity of the segments. |
| Proposition 2.2 | `TopComb.OverlapHelly.nonempty_iInter_of_contractible_or_empty` | proved | In a contractible Hausdorff space whose compact subsets have covering dimension at most n, let at least n + 2 sets be given such that all intersections are contractible or empty. If every n + 1 of them have a common point, then all of them have one. |
| Proposition 2.2, weaker conditions | `TopComb.OverlapHelly.nonempty_iInter_of_contractibleSpace` | proved | It suffices that the intersections of at most n + 1 of the sets are contractible. |
| Lemma 2.1 | `TopComb.OverlapHelly.exists_forall_mem_image_facet` | proved | For a continuous map of the (n + 1)-simplex to a Hausdorff space whose compact subsets have covering dimension at most n, the images of the n + 2 facets have a common point. |
| Proof of Theorem 1.1 | `TopComb.LengthSpaces.IsUniquelyGeodesic.contractibleSpace` | proved | Nonempty convex sets in a uniquely geodesic space are contractible. |
| Introduction, proper spaces | `TopComb.LengthSpaces.isUniquelyGeodesic_of_properSpace` | proved | If segments are unique in a proper space, then they depend continuously on their end points. |
| Introduction, CAT(0) spaces | `TopComb.LengthSpaces.isUniquelyGeodesic_of_isCATZeroSpace` | proved | Every CAT(0) space is uniquely geodesic. |
| Definition of uniquely geodesic spaces | `TopComb.LengthSpaces.isUniquelyGeodesic_iff` | proved | If segments are unique, then their continuous dependence on the end points in the Hausdorff metric is equivalent to the continuity of the parametrizations proportional to arc length. |
| Definition of convex sets | `TopComb.LengthSpaces.isGeodConvex_iff_forall_isSegment` | proved | In a geodesic space a set contains all points between any two of its points if and only if it contains all segments with end points in it. |
| Definition of the compact topological dimension | `TopComb.compactCoveringDim_le_iff` | proved | The compact topological dimension is at most n if and only if every compact subset has covering dimension at most n. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.OverlapHelly.nonempty_iInter_of_isGeodConvex` | [Lean file](../../lib/TopComb/OverlapHelly/GeodesicSpaces.lean) | [Audit](../../lib/Audit/GeodesicHelly.lean) |
| `TopComb.OverlapHelly.nonempty_iInter_of_isGeodConvex_of_catZero` | [Lean file](../../lib/TopComb/OverlapHelly/GeodesicSpaces.lean) | [Audit](../../lib/Audit/GeodesicHelly.lean) |
| `TopComb.OverlapHelly.nonempty_iInter_of_isGeodConvex_of_properSpace` | [Lean file](../../lib/TopComb/OverlapHelly/GeodesicSpaces.lean) | [Audit](../../lib/Audit/GeodesicHelly.lean) |
| `TopComb.OverlapHelly.nonempty_iInter_of_contractible_or_empty` | [Lean file](../../lib/TopComb/OverlapHelly/GeodesicSpaces.lean) | [Audit](../../lib/Audit/GeodesicHelly.lean) |
| `TopComb.OverlapHelly.nonempty_iInter_of_contractibleSpace` | [Lean file](../../lib/TopComb/OverlapHelly/GeodesicSpaces.lean) | [Audit](../../lib/Audit/GeodesicHelly.lean) |
| `TopComb.OverlapHelly.exists_forall_mem_image_facet` | [Lean file](../../lib/TopComb/OverlapHelly/GeodesicSpaces.lean) | [Audit](../../lib/Audit/GeodesicHelly.lean) |
| `TopComb.LengthSpaces.IsUniquelyGeodesic.contractibleSpace` | [Lean file](../../lib/TopComb/LengthSpaces/UniquelyGeodesic.lean) | [Audit](../../lib/Audit/GeodesicHelly.lean) |
| `TopComb.LengthSpaces.isUniquelyGeodesic_of_properSpace` | [Lean file](../../lib/TopComb/LengthSpaces/UniquelyGeodesic.lean) | [Audit](../../lib/Audit/GeodesicHelly.lean) |
| `TopComb.LengthSpaces.isUniquelyGeodesic_of_isCATZeroSpace` | [Lean file](../../lib/TopComb/LengthSpaces/UniquelyGeodesic.lean) | [Audit](../../lib/Audit/GeodesicHelly.lean) |
| `TopComb.LengthSpaces.isUniquelyGeodesic_iff` | [Lean file](../../lib/TopComb/LengthSpaces/UniquelyGeodesic.lean) | [Audit](../../lib/Audit/GeodesicHelly.lean) |
| `TopComb.LengthSpaces.isGeodConvex_iff_forall_isSegment` | [Lean file](../../lib/TopComb/LengthSpaces/UniquelyGeodesic.lean) | [Audit](../../lib/Audit/GeodesicHelly.lean) |
| `TopComb.compactCoveringDim_le_iff` | [Lean file](../../lib/TopComb/Dimension/CompactDimension.lean) | [Audit](../../lib/Audit/GeodesicHelly.lean) |

## Differences from the paper

The dimension is assumed to be at most n in place of equal to n, and n = 0 is included.

The paper does not name the topology for the continuous dependence of the segment on its end points.
The definition here uses the Hausdorff metric, and an equivalent form with parametrizations is
proved.

The families are indexed by a finite set, so sets may be repeated. The condition of Theorem 1.1 for
the empty subfamily says that the space is nonempty.

Lemma 2.1 is derived from a topological central point theorem, which the paper mentions as a second
way; the paper gives a proof with Sperner’s lemma.

Proposition 2.2 is derived from a colorful version for sets with contractible intersections and
needs no induction on the number of sets.


## Not formalized

- The further examples of uniquely geodesic spaces that the introduction quotes: manifolds without
  conjugate points, balls in CAT(κ) spaces, Busemann convex spaces and polyhedral Finsler spaces.
- The equality of the compact topological dimension and the geometric dimension for CAT(κ) spaces,
  which the paper quotes from B. Kleiner.

## Sources consulted

- arXiv:1401.6654v3 (full text)
