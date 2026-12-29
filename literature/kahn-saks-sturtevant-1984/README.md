# A topological approach to evasiveness

Jeff Kahn, Michael Saks, Dean Sturtevant, *A topological approach to evasiveness*, Combinatorica 4
(4) (1984), 297–306.

Source: doi:10.1007/BF02579140 — https://doi.org/10.1007/BF02579140

Formalized in this collection; the authors of the paper were not involved.

A monotone graph property is evasive if in the worst case every pair of vertices must be examined to
decide it. The paper shows that every nontrivial monotone property of graphs or digraphs on a prime
power number of vertices is evasive. The proof applies fixed point theorems of Smith and Oliver to a
simplicial complex. For all numbers v of vertices the complexity is at least v²/4 + o(v²).
Evasiveness of graph properties on a prime power number of vertices and on six vertices, the
collapsibility of nonevasive complexes, and the fixed point theorem for extensions of p-groups by
cyclic groups.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, graphs | `TopComb.isEvasiveGraphProperty_of_card_eq_prime_pow` | proved-weaker | On a set of p^t vertices every graph property that is closed under the removal of edges, holds for some graph and not for all graphs is evasive. Properties closed under the addition of edges, as in the paper, are the complements. Digraph properties are not included. |
| Theorem 1, graphs, equivalence | `TopComb.isEvasiveGraphProperty_iff_of_card_eq_prime_pow` | proved | For p^t ≥ 2 vertices, a graph property that is closed under the removal of edges is evasive if and only if some graph and not every graph has it. |
| Monotone properties and complements | `TopComb.EvasiveProperties.isEvasiveProblem_compl_iff` | proved | A property and its complement are evasive at the same time. |
| Proposition 1 | `TopComb.IsNonevasive.collapsible` | proved | A nonevasive complex is collapsible. |
| Proposition 1, the converse | `TopComb.StrictImplications.exists_collapsible_not_isNonevasive` | proved | There is a collapsible complex that is not nonevasive. |
| Corollary 1 (compare) | `TopComb.isSingularModAcyclic_of_collapsible` | proved-weaker | A collapsible complex is acyclic with coefficients in 𝔽ₚ, for every prime p. Corollary 1 has integer coefficients. |
| Theorem 2, invariant simplices | `TopComb.exists_invariant_mem_of_isSingularModAcyclic` | proved-weaker | Let G have a normal p-subgroup with cyclic quotient. If a finite complex is invariant under G and acyclic with coefficients in 𝔽ₚ, some simplex is a union of orbits; for a transitive action this is the simplex on all points. Theorem 2 allows a further quotient that is a q-group, and assumes integral acyclicity. |
| Corollary to Theorem 2 | `TopComb.IsNonevasive.univ_mem_of_isPretransitive` | proved-weaker | If G has a normal p-subgroup with cyclic quotient and acts transitively on the points, a nonevasive invariant complex contains the simplex on all points. |
| Theorem 4 (R. Oliver) | `TopComb.eulerChar_fixedPoints_realization_eq_one` | proved | If G has a normal p-subgroup with cyclic quotient and acts on a finite complex that is acyclic with coefficients in 𝔽ₚ, the fixed point set in the realization has Euler characteristic 1. |
| Theorem 5 (R. Oliver) | `TopComb.nonempty_fixedPoints_realization` | proved-weaker | The fixed point set is nonempty under the hypotheses of Theorem 4. Theorem 5 allows a further quotient that is a q-group, for integrally acyclic complexes. |
| Section 4, six vertices | `TopComb.EvasiveProperties.isEvasiveGraphProperty_of_card_eq_six` | proved | Every graph property on six vertices that is closed under the removal of edges, holds for some graph and not for all graphs is evasive. |
| At most nine vertices (further result) | `TopComb.EvasiveProperties.isEvasiveGraphProperty_of_card_le_nine` | proved | The conclusion for two to nine vertices. It follows from Theorem 1 and the case of six vertices; the paper does not state it separately. |
| Remark on prime power ground sets (R. Rivest, J. Vuillemin) | `TopComb.isEvasiveFamily_of_isPretransitive` | proved | For a transitive group action on a prime power number of points, every invariant family of subsets that contains the empty set but not the set of all points is evasive. |
| Example of Illies | `TopComb.exists_invariant_not_isEvasiveFamily` | proved | On twelve points there is a transitive group action and an invariant family that contains the empty set but not the set of all points and is not evasive. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.isEvasiveGraphProperty_of_card_eq_prime_pow` | [Lean file](../../lib/TopComb/Evasive/PrimePower.lean) | [Audit](../../lib/Audit/EvasiveFixedPoints.lean) |
| `TopComb.isEvasiveGraphProperty_iff_of_card_eq_prime_pow` | [Lean file](../../lib/TopComb/Evasive/PrimePower.lean) | [Audit](../../lib/Audit/EvasiveFixedPoints.lean) |
| `TopComb.EvasiveProperties.isEvasiveProblem_compl_iff` | [Lean file](../../lib/TopComb/EvasiveProperties/OrbitSums.lean) | [Audit](../../lib/Audit/EvasiveProperties.lean) |
| `TopComb.IsNonevasive.collapsible` | [Lean file](../../lib/TopComb/Evasive/Nonevasive.lean) | [Audit](../../lib/Audit/Nonevasive.lean) |
| `TopComb.StrictImplications.exists_collapsible_not_isNonevasive` | [Lean file](../../lib/TopComb/StrictImplications/Overview.lean) | [Audit](../../lib/Audit/StrictImplications.lean) |
| `TopComb.isSingularModAcyclic_of_collapsible` | [Lean file](../../lib/TopComb/Evasive/FixedPoints.lean) | [Audit](../../lib/Audit/EvasiveFixedPoints.lean) |
| `TopComb.exists_invariant_mem_of_isSingularModAcyclic` | [Lean file](../../lib/TopComb/Evasive/FixedPoints.lean) | [Audit](../../lib/Audit/EvasiveFixedPoints.lean) |
| `TopComb.IsNonevasive.univ_mem_of_isPretransitive` | [Lean file](../../lib/TopComb/Evasive/FixedPoints.lean) | [Audit](../../lib/Audit/EvasiveFixedPoints.lean) |
| `TopComb.eulerChar_fixedPoints_realization_eq_one` | [Lean file](../../lib/TopComb/Evasive/FixedPoints.lean) | [Audit](../../lib/Audit/EvasiveFixedPoints.lean) |
| `TopComb.nonempty_fixedPoints_realization` | [Lean file](../../lib/TopComb/Evasive/FixedPoints.lean) | [Audit](../../lib/Audit/EvasiveFixedPoints.lean) |
| `TopComb.EvasiveProperties.isEvasiveGraphProperty_of_card_eq_six` | [Lean file](../../lib/TopComb/EvasiveProperties/SixVertices.lean) | [Audit](../../lib/Audit/EvasiveProperties.lean) |
| `TopComb.EvasiveProperties.isEvasiveGraphProperty_of_card_le_nine` | [Lean file](../../lib/TopComb/EvasiveProperties/SixVertices.lean) | [Audit](../../lib/Audit/EvasiveProperties.lean) |
| `TopComb.isEvasiveFamily_of_isPretransitive` | [Lean file](../../lib/TopComb/Evasive/TransitiveFamily.lean) | [Audit](../../lib/Audit/DecisionTrees.lean) |
| `TopComb.exists_invariant_not_isEvasiveFamily` | [Lean file](../../lib/TopComb/Evasive/Illies.lean) | [Audit](../../lib/Audit/DecisionTrees.lean) |

## Differences from the paper

The formal graph properties are closed under the removal of edges, those of the paper under the
addition of edges. The complement exchanges the two conditions and keeps evasiveness.

Nonevasive complexes are defined by links and deletions; the equivalence with decision trees is a
separate theorem of the library.

The formal fixed point theorems are for groups with a normal p-subgroup and cyclic quotient. The
paper also allows such a group to be followed by a quotient that is a q-group.


## Not formalized

- Theorem 1 for properties of digraphs.
- Theorems 2 and 5 for groups with a further quotient of prime power order.
- Theorem 6: the asymptotic lower bound v²/4 + o(v²).

## Sources consulted

- Printed paper (full text, pp. 297–306)
