# Not all simplicial polytopes are weakly vertex-decomposable

Jesús A. De Loera, Steven Klee, *Not all simplicial polytopes are weakly vertex-decomposable*, arXiv
(2012).

Source: arXiv:1203.1676 — https://arxiv.org/abs/1203.1676

Formalized in this collection; the authors of the paper were not involved.

Weakly vertex-decomposable complexes have a small diameter. The polytopes that are polar to certain
transportation polytopes with two rows are simplicial and not weakly vertex-decomposable. Theorems
3.1 and 3.2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.1 | `TopComb.Polytopes.polar_transportationPolytope_even` | proved | A polytope polar to the 2 × (2m + 1) transportation polytope with margins (2m + 1, 2m + 1) and (2, …, 2) is simplicial of dimension 2m and not weakly vertex-decomposable, for m ≥ 2. |
| Theorem 3.2 | `TopComb.Polytopes.polar_transportationPolytope_odd` | proved | The same in dimension 2m - 1 for the 2 × 2m transportation polytope with margins (2m - 1, 2m + 1) and (2, …, 2), for m ≥ 3. |
| Both theorems, common form | `TopComb.Polytopes.polar_transportationPolytope_two` | proved | The statement for row sums 2q + 1 and 2p + 1 and p + q + 1 columns of sum 2, for all p, q ≥ 2. |
| Existence of the polars | `TopComb.Polytopes.exists_polar_transportationPolytope_two` | proved | A polar polytope exists in the Euclidean space of dimension p + q. |
| Section 3, all dimensions | `TopComb.Polytopes.exists_isSimplicial_not_isWeaklyVertexDecomposable` | proved | In every dimension d ≥ 4 there is a simplicial polytope that is not weakly vertex-decomposable. |
| Proof of Theorem 3.1, facets | `TopComb.Polytopes.exists_boundaryComplex_eq_map_twoRowComplex` | proved | The faces of the boundary complex are the sets of entries with no two in the same column and at most p and q in the two rows. |
| Proof of Theorem 3.1, deletions | `TopComb.not_isWeaklyVertexDecomposable_twoRowComplex` | proved | After the deletion of at most three vertices this complex is not pure. |
| Section 2.1, relabelings | `TopComb.isWeaklyDecomposable_map_iff` | proved | Weak k-decomposability is invariant under injective relabelings of the vertices. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytopes.polar_transportationPolytope_even` | [Lean file](../../lib/TopComb/Polytopes/NotWeaklyVertexDecomposable.lean) | [Audit](../../lib/Audit/NotWeaklyVertexDecomposable.lean) |
| `TopComb.Polytopes.polar_transportationPolytope_odd` | [Lean file](../../lib/TopComb/Polytopes/NotWeaklyVertexDecomposable.lean) | [Audit](../../lib/Audit/NotWeaklyVertexDecomposable.lean) |
| `TopComb.Polytopes.polar_transportationPolytope_two` | [Lean file](../../lib/TopComb/Polytopes/NotWeaklyVertexDecomposable.lean) | [Audit](../../lib/Audit/NotWeaklyVertexDecomposable.lean) |
| `TopComb.Polytopes.exists_polar_transportationPolytope_two` | [Lean file](../../lib/TopComb/Polytopes/NotWeaklyVertexDecomposable.lean) | [Audit](../../lib/Audit/NotWeaklyVertexDecomposable.lean) |
| `TopComb.Polytopes.exists_isSimplicial_not_isWeaklyVertexDecomposable` | [Lean file](../../lib/TopComb/Polytopes/NotWeaklyVertexDecomposable.lean) | [Audit](../../lib/Audit/NotWeaklyVertexDecomposable.lean) |
| `TopComb.Polytopes.exists_boundaryComplex_eq_map_twoRowComplex` | [Lean file](../../lib/TopComb/Polytopes/NotWeaklyVertexDecomposable.lean) | [Audit](../../lib/Audit/NotWeaklyVertexDecomposable.lean) |
| `TopComb.not_isWeaklyVertexDecomposable_twoRowComplex` | [Lean file](../../lib/TopComb/Evasive/TwoRowComplexes.lean) | [Audit](../../lib/Audit/NotWeaklyVertexDecomposable.lean) |
| `TopComb.isWeaklyDecomposable_map_iff` | [Lean file](../../lib/TopComb/Evasive/WeaklyDecomposable.lean) | [Audit](../../lib/Audit/NotWeaklyVertexDecomposable.lean) |

## Differences from the paper

The polar polytope is any polytope whose face lattice is isomorphic to the opposite of the face
lattice of the transportation polytope, because the transportation polytope is not full-dimensional.

Theorem 3.1 is proved for m ≥ 2, which adds examples in dimension 4.


## Not formalized

- The theorems on diameters and on transportation polytopes that the paper quotes in Section 2.

## Sources consulted

- arXiv:1203.1676v1 (full text)
