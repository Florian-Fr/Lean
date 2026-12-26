# Combinatorial geometries, convex polyhedra, and Schubert cells

I. M. Gelfand, R. M. Goresky, R. D. MacPherson, V. V. Serganova, *Combinatorial geometries, convex
polyhedra, and Schubert cells*, Adv. Math. 63 (1987), 301–316.

Source: doi:10.1016/0001-8708(87)90059-4 — https://doi.org/10.1016/0001-8708(87)90059-4

Formalized in this collection; the authors of the paper were not involved.

Three decompositions of the Grassmannian coincide, and matroids correspond to polytopes with edges
in prescribed directions. Theorem 4.1, the characterization of matroids by the edges of their
polytopes. The theorems on the decompositions of the Grassmannian are not formalized.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 4.1 | `TopComb.MatroidGeometry.exists_matroid_iff_edges` | proved | A family of subsets of a finite set is the family of the bases of a matroid if and only if it is nonempty and every edge of the convex hull of the indicator vectors is parallel to a difference e_i − e_j. |
| Theorem 4.1, uniqueness | `TopComb.MatroidGeometry.extremePoints_matroidPolytope` | proved | The vertices of the matroid polytope are the indicator vectors of the bases. So the polytope determines the matroid. |
| Theorem 4.1, edges | `TopComb.MatroidGeometry.isFace_segment_matroidPolytope_iff` | proved | Two bases are joined by an edge if and only if one is obtained from the other by the exchange of one element. |
| Section 4, hypersimplex | `TopComb.MatroidGeometry.matroidPolytope_uniformMatroid` | proved | The matroid polytope of the uniform matroid is the hypersimplex. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MatroidGeometry.exists_matroid_iff_edges` | [Lean file](../../lib/TopComb/MatroidGeometry/MatroidPolytope.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.MatroidGeometry.extremePoints_matroidPolytope` | [Lean file](../../lib/TopComb/MatroidGeometry/MatroidPolytope.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.MatroidGeometry.isFace_segment_matroidPolytope_iff` | [Lean file](../../lib/TopComb/MatroidGeometry/MatroidPolytope.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.MatroidGeometry.matroidPolytope_uniformMatroid` | [Lean file](../../lib/TopComb/MatroidGeometry/UniformMatroid.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |

## Differences from the paper

The paper starts with a polyhedron in the hypersimplex whose vertices are vertices of the
hypersimplex. Lean starts with a family of subsets and does not assume that they have the same
number of elements.

An edge is a translate of e_i − e_j in the paper. In Lean it is parallel to such a vector. For edges
between indicator vectors both conditions are equivalent.


## Not formalized

- The theorem of Section 2.4: two points of the Grassmannian have the same matroid if and only if
  their torus orbits have the same image under the moment map.
- The theorem of Section 3.2: the decomposition of the Grassmannian by matroids is the common
  refinement of the decompositions into Schubert cells for all orders of the coordinates.
- The introduction calls the coincidence of these three decompositions the main result. It is not
  formalized.
- The example of the Fano matroid in Section 4.5.

## Sources consulted

- Adv. Math. 63 (1987), 301–316 (full text; the theorems of Section 2.4 on p. 308 and Section 3.2 on
  p. 309, Theorem 4.1 on p. 311, Section 4.5)
