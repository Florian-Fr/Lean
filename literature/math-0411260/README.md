# Matroid polytopes, nested sets and Bergman fans

Eva Maria Feichtner, Bernd Sturmfels, *Matroid polytopes, nested sets and Bergman fans*, arXiv
preprint (2004).

Source: arXiv:math/0411260 — https://arxiv.org/abs/math/0411260

Formalized in this collection; the authors of the paper were not involved.

The Bergman complex of a matroid is triangulated by the nested set complexes of the lattice of
flats. The triangulation of the Bergman fan by nested sets (Theorem 4.1), the homotopy type
(Corollary 4.3), the inequalities and the dimension of the matroid polytope (Propositions 2.3 and
2.4), and the polytopes of building sets (Theorem 3.14).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 4.1, the fan | `TopComb.MatroidGeometry.isFanComplex_nestedSetComplex` | proved | For a building set of the lattice of flats that contains the ground set, every vector of the Bergman fan is in exactly one way the sum of a constant vector and a nonnegative combination of the indicator vectors of a nested set. |
| Theorem 4.1, the complex | `TopComb.MatroidGeometry.exists_homeomorph_nestedSetComplex_bergmanComplex` | proved | The nested set complex is homeomorphic to the Bergman complex, with an explicit map. |
| Theorem 4.1, constant matroid on each cell | `TopComb.MatroidGeometry.initialMatroid_eq_of_support_eq` | proved | The matroid of the optimal bases is constant on the relative interior of each cone of the nested set fan, so that the fan refines the Bergman fan. |
| Corollary 4.3 (F. Ardila, C. Klivans) | `TopComb.MatroidGeometry.nonempty_homotopyEquiv_sphereWedge_bergmanComplex` | proved | The homotopy type of the Bergman complex. |
| Theorem 4.4 (compare) | `TopComb.MatroidGeometry.isMaxWeightBase_linearCombination_iff` | proved-weaker | A base is optimal for a vector in the cone of a nested set if and only if it contains a basis of every flat of the nested set. The paper describes the matroid of these bases as a direct sum. |
| Proposition 2.3 (J. Edmonds) | `TopComb.MatroidGeometry.matroidPolytope_eq_of_isFlat` | proved | The matroid polytope is described by the rank inequalities of the flats. |
| Proposition 2.4 | `TopComb.MatroidGeometry.affineDim_matroidPolytope` | proved | The dimension of the matroid polytope is the number of elements minus the number of connected components. |
| Proposition 2.5, (1) and (2) | `TopComb.MatroidGeometry.mem_bergmanFan_iff_loopless` | proved | A vector lies in the Bergman fan if and only if the matroid of its optimal bases has no loops. |
| Theorem 3.14, the faces | `TopComb.Polytopes.IsBuildingSet.tightSystem` | proved | For a building set of subsets of a finite set that contains the whole set, the faces of the Minkowski sum of the simplices correspond to the nested sets. |
| Theorem 3.14, the dimension | `TopComb.Polytopes.IsBuildingSet.affineDim_nestohedron` | proved | The polytope has dimension r − 1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MatroidGeometry.isFanComplex_nestedSetComplex` | [Lean file](../../lib/TopComb/MatroidGeometry/NestedSetFan.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.MatroidGeometry.exists_homeomorph_nestedSetComplex_bergmanComplex` | [Lean file](../../lib/TopComb/MatroidGeometry/NestedSetFan.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.MatroidGeometry.initialMatroid_eq_of_support_eq` | [Lean file](../../lib/TopComb/MatroidGeometry/InitialMatroid.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.MatroidGeometry.nonempty_homotopyEquiv_sphereWedge_bergmanComplex` | [Lean file](../../lib/TopComb/MatroidGeometry/BergmanComplex.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.MatroidGeometry.isMaxWeightBase_linearCombination_iff` | [Lean file](../../lib/TopComb/MatroidGeometry/NestedSetFan.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.MatroidGeometry.matroidPolytope_eq_of_isFlat` | [Lean file](../../lib/TopComb/MatroidGeometry/MatroidPolytope.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.MatroidGeometry.affineDim_matroidPolytope` | [Lean file](../../lib/TopComb/MatroidGeometry/PolytopeDimension.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.MatroidGeometry.mem_bergmanFan_iff_loopless` | [Lean file](../../lib/TopComb/MatroidGeometry/InitialMatroid.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.Polytopes.IsBuildingSet.tightSystem` | [Lean file](../../lib/TopComb/Polytopes/Nestohedron.lean) | [Audit](../../lib/Audit/PermutohedraAssociahedra.lean) |
| `TopComb.Polytopes.IsBuildingSet.affineDim_nestohedron` | [Lean file](../../lib/TopComb/Polytopes/Nestohedron.lean) | [Audit](../../lib/Audit/PermutohedraAssociahedra.lean) |

## Differences from the paper

The nested set complex in Lean leaves out the greatest element of the lattice, which lies in the
building set.

The matroid has no loops, and its ground set is the whole index set.


## Not formalized

- Theorem 2.7: the Bergman complex as a subcomplex of the boundary of the dual matroid polytope, and
  Proposition 2.6 on flacets.
- Theorem 4.2 on local Bergman complexes, and Theorem 4.4 as a direct sum of matroids.
- Theorem 5.3: the nested set complex of the connected flats equals the Bergman complex if and only
  if M[F, G] is connected for all flats F ⊂ G with G connected.
- Theorem 6.1: the morphism from the wonderful to the tropical compactification.
- The unimodularity of the fans in Proposition 3.6 and Theorem 3.14.

## Sources consulted

- https://arxiv.org/abs/math/0411260v1 (full text; Propositions 2.3–2.6, Theorems 2.7, 3.14, 4.1,
  4.2, 4.4, 5.3 and 6.1, Corollary 4.3)
