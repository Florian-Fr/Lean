# Polytopal Bier spheres and nonrealizable central symmetries

Thiago Holleben, Yirong Yang, *Polytopal Bier spheres and nonrealizable central symmetries*,
preprint (2026).

Source: arXiv:2608.07233 — https://arxiv.org/abs/2608.07233

Formalized in this collection; the authors of the paper were not involved.

The Bier sphere of a simplicial complex is the deleted join of the complex and its Alexander dual.
It is centrally symmetric if the complex is equal to its dual. The paper gives a combinatorial
condition on the complex under which the Bier sphere is not the boundary of a centrally symmetric
polytope. If the sphere is polytopal, then it is the boundary of a polytope with a combinatorial
symmetry that no realization has, and its realization space is not contractible. The formalization
contains an explicit family of such polytopal Bier spheres in all even dimensions from 4 on.
Theorems 1.1, 1.2 and 3.15, Propositions 3.1, 3.2, 3.4, 3.7, 3.8 and 3.14, Lemma 3.10, and Lemma
3.12 for symmetries of order two.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1, with polytopality | `TopComb.BierSymmetry.exists_bier_not_isCsPolytopal` | proved | For every even d ≥ 6 and 2 ≤ k ≤ (d − 2)/2 there is a complex on d elements, equal to its Alexander dual, whose Bier sphere has dimension d − 2 and 2d vertices, is cs k-neighborly and polytopal, and is not cs-polytopal. |
| Theorem 1.1, k = d/2 | `TopComb.BierSymmetry.not_exists_bier_isCsNeighborly_half` | proved | For even d ≥ 4 no Bier sphere of a complex on d elements with 2d vertices is cs d/2-neighborly. |
| Theorem 1.2, Bier spheres | `TopComb.BierSymmetry.exists_bier_noncontractible` | proved | For every odd d ≥ 5 there is a cs-neighborly Bier sphere of dimension d − 1 that is polytopal and not cs-polytopal. Its realization space is not empty and not contractible. |
| Theorem 1.2, all dimensions | `TopComb.BierSymmetry.exists_sphere_noncontractible` | proved | For every d ≥ 5 there is a sphere of dimension d − 1 with 2(d + 1) vertices that is cs ⌊(d − 1)/2⌋-neighborly, polytopal and not cs-polytopal. Its realization space is not empty and not contractible. |
| Theorem 1.1, polytopality of the family | `TopComb.BierSymmetry.isPolytopal_parityComplex` | proved | Let the complex consist of all sets with fewer than n/2 elements and the sets with n/2 elements that contain an odd number of three fixed elements. Its Bier sphere is polytopal. |
| Theorem 1.1, symmetry of the family | `TopComb.BierSymmetry.not_isCsPolytopal_parityComplex` | proved | For even n ≥ 6 this Bier sphere is not cs-polytopal. |
| Proposition 3.1 | `TopComb.BierSymmetry.isCentralSymmetry_bierPre` | proved | If a complex is equal to its Alexander dual, then the exchange of the two copies of the ground set is a central symmetry of the Bier sphere. |
| Proposition 3.2 | `TopComb.BierSymmetry.isCsNeighborly_bierPre_iff` | proved | For 1 ≤ k ≤ (n − 1)/2 the Bier sphere has 2n vertices and is cs k-neighborly for the exchange of the two copies if and only if the complex is equal to its dual and contains all sets with at most k elements. |
| Proposition 3.2, arbitrary symmetry | `TopComb.BierSymmetry.isCsNeighborly_bierPre_iff'` | proved | For k ≥ 2 the same holds for every central symmetry of the Bier sphere. |
| Proposition 3.4 | `TopComb.BierSymmetry.not_isCsPolytopal_of_isCsNeighborly` | proved | If the Bier sphere is cs k-neighborly with k ≥ 2 and four sets C ∪ {r}, the complement of C ∪ {l}, D ∪ {l} and the complement of D ∪ {r} are faces of the complex, then the Bier sphere is not cs-polytopal. |
| Proposition 3.4, combinatorial form | `TopComb.BierSymmetry.not_isCsPolytopal_of_exchange` | proved | The same for a complex that is equal to its dual and contains all sets with at most two elements. |
| Proposition 3.7, polytopality | `TopComb.BierSymmetry.isPolytopal_suspension` | proved | The suspension of a polytopal complex is polytopal. |
| Proposition 3.7, central symmetry | `TopComb.BierSymmetry.isCsPolytopal_of_suspension` | proved | If the suspension of a complex is cs-polytopal, then so is the complex. |
| Proposition 3.7, neighborliness | `TopComb.BierSymmetry.IsCsNeighborly.suspension` | proved | The suspension of a cs k-neighborly complex with at least 2k vertices is cs k-neighborly. |
| Proposition 3.8 | `TopComb.BierSymmetry.not_isCsPolytopal_bekSphere` | proved | The Bokowski–Ewald–Kleinschmidt sphere is not cs-polytopal. |
| Section 3.3, polytopality | `TopComb.BierSymmetry.isPolytopal_bekSphere` | proved | The Bokowski–Ewald–Kleinschmidt sphere is polytopal, with ten explicit integral points. |
| Section 3.3, dimension | `TopComb.BierSymmetry.isCombinatorialSphere_bekSphere` | proved | The Bokowski–Ewald–Kleinschmidt sphere is a combinatorial sphere of dimension 3. |
| Section 3.4, the Bokowski–Ewald–Kleinschmidt sphere | `TopComb.BierSymmetry.not_contractibleSpace_realizationSpace_bekSphere` | proved | Its realization space is not empty and not contractible. |
| Lemma 3.10 | `TopComb.BierSymmetry.not_exists_affineMap` | proved | If a complex with a central symmetry is not cs-polytopal, then for no polytope with this boundary complex an affine map induces the symmetry. |
| Lemma 3.12, order two | `TopComb.BierSymmetry.exists_eq_relabel_of_contractible` | proved | If the realization space of a combinatorial sphere is contractible, then every symmetry of order two of the sphere has a fixed point on it. |
| Proposition 3.14 | `TopComb.BierSymmetry.not_contractibleSpace_realizationSpace` | proved | If a combinatorial sphere with a central symmetry is not cs-polytopal, then its realization space is not contractible. |
| Proposition 3.14, existence | `TopComb.BierSymmetry.nonempty_realizationSpace` | proved | The realization space of a polytopal combinatorial sphere of dimension e is not empty in dimension e + 1. |
| Theorem 3.15 | `TopComb.BierSymmetry.not_contractibleSpace_of_exchange` | proved | If a complex satisfies the conditions of Proposition 3.4 and its Bier sphere is polytopal, then the realization space is not empty and not contractible. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.BierSymmetry.exists_bier_not_isCsPolytopal` | [Lean file](../../lib/TopComb/BierSymmetry/Overview.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.not_exists_bier_isCsNeighborly_half` | [Lean file](../../lib/TopComb/BierSymmetry/Overview.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.exists_bier_noncontractible` | [Lean file](../../lib/TopComb/BierSymmetry/Overview.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.exists_sphere_noncontractible` | [Lean file](../../lib/TopComb/BierSymmetry/Overview.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.isPolytopal_parityComplex` | [Lean file](../../lib/TopComb/BierSymmetry/ParityComplex.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.not_isCsPolytopal_parityComplex` | [Lean file](../../lib/TopComb/BierSymmetry/Overview.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.isCentralSymmetry_bierPre` | [Lean file](../../lib/TopComb/BierSymmetry/CentralSymmetry.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.isCsNeighborly_bierPre_iff` | [Lean file](../../lib/TopComb/BierSymmetry/CentralSymmetry.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.isCsNeighborly_bierPre_iff'` | [Lean file](../../lib/TopComb/BierSymmetry/CentralSymmetry.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.not_isCsPolytopal_of_isCsNeighborly` | [Lean file](../../lib/TopComb/BierSymmetry/Obstruction.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.not_isCsPolytopal_of_exchange` | [Lean file](../../lib/TopComb/BierSymmetry/Obstruction.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.isPolytopal_suspension` | [Lean file](../../lib/TopComb/BierSymmetry/Suspension.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.isCsPolytopal_of_suspension` | [Lean file](../../lib/TopComb/BierSymmetry/Suspension.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.IsCsNeighborly.suspension` | [Lean file](../../lib/TopComb/BierSymmetry/Suspension.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.not_isCsPolytopal_bekSphere` | [Lean file](../../lib/TopComb/BierSymmetry/BokowskiEwaldKleinschmidt.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.isPolytopal_bekSphere` | [Lean file](../../lib/TopComb/BierSymmetry/BokowskiEwaldKleinschmidt.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.isCombinatorialSphere_bekSphere` | [Lean file](../../lib/TopComb/BierSymmetry/BokowskiEwaldKleinschmidt.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.not_contractibleSpace_realizationSpace_bekSphere` | [Lean file](../../lib/TopComb/BierSymmetry/BokowskiEwaldKleinschmidt.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.not_exists_affineMap` | [Lean file](../../lib/TopComb/BierSymmetry/RealizationSpaces.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.exists_eq_relabel_of_contractible` | [Lean file](../../lib/TopComb/BierSymmetry/RealizationSpaces.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.not_contractibleSpace_realizationSpace` | [Lean file](../../lib/TopComb/BierSymmetry/RealizationSpaces.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.nonempty_realizationSpace` | [Lean file](../../lib/TopComb/BierSymmetry/RealizationSpaces.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |
| `TopComb.BierSymmetry.not_contractibleSpace_of_exchange` | [Lean file](../../lib/TopComb/BierSymmetry/Overview.lean) | [Audit](../../lib/Audit/BierSymmetry.lean) |

## Differences from the paper

Theorem 1.1 is formalized for 2 ≤ k ≤ (d − 2)/2, the range of Proposition 3.4. The paper states the
range 2 ≤ k ≤ d/2. For k = d/2 there is no such Bier sphere, and this is formalized too.

The paper proves polytopality for d = 6 by a computation and for 2098 sampled complexes with d
between 8 and 18. The formalization proves polytopality for one explicit complex for every even d ≥
6. The polytope is given by linear inequalities.

In Theorem 1.2 the paper states cs-neighborliness, that is, cs ⌊d/2⌋-neighborliness, for spheres of
dimension d − 1 for all d ≥ 5. The formal statement has ⌊(d − 1)/2⌋, which is the same number for
odd d. For even d the spheres are suspensions, which keep the neighborliness of the Bier sphere in
dimension d − 2.

Lemma 3.12 is formalized for symmetries of order two. The paper uses Smith theory for all prime
orders. The formal proof maps the realization space injectively and continuously to a space of
matrices and applies the Borsuk–Ulam theorem.

Proposition 3.4 is formalized without the condition that C and D have (n − 2)/2 elements. The proof
uses weights on the ground set, which play the role of the centrally symmetric Gale transform of
McMullen and Shephard.

In Lemma 3.10 the formal proof considers the vertices at which an invariant linear functional is
maximal. The paper considers the eigenvalues of the affine symmetry.

The paper cites the polytopality of the Bokowski–Ewald–Kleinschmidt sphere. The formalization proves
it with integral coordinates.

Realization spaces consist of families of labelled points modulo affine isomorphisms, with the
quotient topology.


## Not formalized

- Theorem 1.3, by which all Bier spheres with at most 12 vertices are polytopal, and the algorithm
  of Section 4 with Proposition 4.1.
- The consequence of Theorem 1.3 that all Bier spheres in Theorem 1.1 with d = 6 are polytopal, and
  the 2098 sampled polytopes for d > 6.
- Theorem 3.3 on centrally symmetric diagrams of McMullen and Shephard as a separate statement.
- Lemma 3.12 for symmetries of odd prime order.
- Theorem 1.2 with cs ⌊d/2⌋-neighborly spheres for even d.
- The questions and problems of Section 5.

## Sources consulted

- arXiv:2608.07233v1 (full text)
