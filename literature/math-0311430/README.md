# On the topology of nested set complexes

Eva Maria Feichtner, Irene Müller, *On the topology of nested set complexes*, arXiv preprint (2003).

Source: arXiv:math/0311430 — https://arxiv.org/abs/math/0311430

Formalized in this collection; the authors of the paper were not involved.

Nested set complexes of a finite meet-semilattice have the topology of the order complex, for every
building set. The homotopy type (Proposition 3.3) and the homeomorphism type (Corollary 4.3), and
the passage between building sets by stellar subdivisions (Theorem 4.2) in combinatorial form.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Proposition 3.3 and Corollary 4.3 | `TopComb.MatroidGeometry.nonempty_homeomorph_semilatticeNestedSetComplex_orderComplex` | proved | For a finite meet-semilattice and a building set the nested set complex is homeomorphic to the order complex of the elements different from the least one. |
| Theorem 4.2, for lattices | `TopComb.MatroidGeometry.reflTransGen_stellarSubdivision_nestedSetComplex` | proved-weaker | For building sets H ⊆ G of a finite lattice that contain the greatest element, the complex of G is obtained from the complex of H by stellar subdivisions. |
| Theorem 4.2, one step | `TopComb.MatroidGeometry.nestedSetComplex_eq_stellarSubdivision` | proved-weaker | The addition of one element to a building set is the stellar subdivision at the face of its factors. |
| Corollary 4.3, for lattices | `TopComb.MatroidGeometry.nonempty_homeomorph_nestedSetComplex_orderComplex` | proved | The reduced nested set complex of a lattice is homeomorphic to the order complex of the proper part. |
| Definition 2.1 | `TopComb.MatroidGeometry.isLatticeBuildingSet_iff` | proved | Building sets described by joins instead of an isomorphism of intervals. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MatroidGeometry.nonempty_homeomorph_semilatticeNestedSetComplex_orderComplex` | [Lean file](../../lib/TopComb/MatroidGeometry/SemilatticeNestedSets.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.MatroidGeometry.reflTransGen_stellarSubdivision_nestedSetComplex` | [Lean file](../../lib/TopComb/MatroidGeometry/NestedSetComplex.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.MatroidGeometry.nestedSetComplex_eq_stellarSubdivision` | [Lean file](../../lib/TopComb/MatroidGeometry/NestedSetComplex.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.MatroidGeometry.nonempty_homeomorph_nestedSetComplex_orderComplex` | [Lean file](../../lib/TopComb/MatroidGeometry/NestedSetComplex.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.MatroidGeometry.isLatticeBuildingSet_iff` | [Lean file](../../lib/TopComb/MatroidGeometry/BuildingSet.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |

## Differences from the paper

Corollary 4.3 assumes that the semilattice is atomic. Lean has no such assumption, so that
Proposition 3.3 and Corollary 4.3 become one statement.

Theorem 4.2 is about simplicial fans spanned by characteristic vectors. The Lean statement is about
the abstract simplicial complexes.


## Not formalized

- Theorem 4.2 for the fans, with the equality of their supports, for an arbitrary atomic
  meet-semilattice.

## Sources consulted

- https://arxiv.org/abs/math/0311430v1 (full text; Definitions 2.1 and 2.2, Proposition 3.3, Theorem
  4.2 and Corollary 4.3)
