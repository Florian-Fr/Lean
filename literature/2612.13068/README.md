# A combinatorial Dold theorem with a combinatorial proof

Pritam Chandra Pramanik, *A combinatorial Dold theorem with a combinatorial proof*, preprint (2026).

Source: arXiv:2612.13068 — https://arxiv.org/abs/2612.13068

Formalized in this collection; the authors of the paper were not involved.

Dold’s theorem says that there is no equivariant map from an n-connected space to a free space of
dimension at most n, for a finite group of at least two elements. The paper states a version for
simplicial complexes in which a condition on a gradient vector field replaces connectivity, and
proves it with finite chains only. Theorem 1.3, Lemmas 3.1, 3.3, 3.4 and 3.5, and Proposition 3.2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.3 | `TopComb.not_exists_equivariant_simplicialMap_zmod` | proved | For p prime there is no equivariant simplicial map from a combinatorially n-connected finite free ℤ/p-simplicial complex to a free ℤ/p-simplicial complex of dimension at most n. |
| Theorem 1.3 for finite groups | `TopComb.not_exists_equivariant_simplicialMap` | proved | The same for every finite group with at least two elements. |
| Lemma 3.1 | `TopComb.chainLefschetzNumber_eq_one_of_cone` | proved | A chain map from a finite simplicial cone to itself that maps vertices to vertices has the Lefschetz number 1. |
| Proposition 3.2 | `TopComb.not_exists_equivariant_chainMap_join` | proved | For a finite group G with at least two elements there is no equivariant chain map from the join of n + 1 copies of G to the join of n copies that maps vertices to vertices. |
| Lemma 3.3 | `TopComb.PosetMatching.IsGradient.eq_zero_of_map_eq_zero` | proved | A cycle that is supported on the larger elements of the pairs of a gradient vector field is zero. |
| Lemma 3.4 | `TopComb.PosetMatching.IsGradient.map_criticalChain_apply` | proved | The coefficient of the smaller element of a pair in the boundary of the critical chain of a critical simplex is zero. |
| Lemma 3.5 | `TopComb.PosetMatching.IsGradient.faceBoundary_sum_criticalChain` | proved | If a gradient vector field has no critical q-simplices, every q-cycle is the boundary of an explicit combination of critical chains. |
| Lemma 3.5, homology | `TopComb.IsCombinatoriallyConnected.isAcyclicBelow` | proved | The reduced homology of a finite combinatorially n-connected complex vanishes in the dimensions up to n, for every commutative ring of coefficients. |
| Definition 1.2, gradient vector fields | `TopComb.PosetMatching.isGradient_iff_isAcyclic` | proved | A discrete vector field has no nontrivial closed trajectories if and only if the matching is acyclic. |
| Equivariant chain maps | `TopComb.IsFreeSimplicialGComplex.exists_equivariant_chainMap` | proved | There are equivariant chain maps, up to dimension m - 1, from a free complex to a complex with a group action whose reduced homology vanishes in the dimensions up to m - 2. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.not_exists_equivariant_simplicialMap_zmod` | [Lean file](../../lib/TopComb/Index/CombinatorialDold.lean) | [Audit](../../lib/Audit/CombinatorialDold.lean) |
| `TopComb.not_exists_equivariant_simplicialMap` | [Lean file](../../lib/TopComb/Index/CombinatorialDold.lean) | [Audit](../../lib/Audit/CombinatorialDold.lean) |
| `TopComb.chainLefschetzNumber_eq_one_of_cone` | [Lean file](../../lib/TopComb/LefschetzFixedPoint/ChainMaps.lean) | [Audit](../../lib/Audit/CombinatorialDold.lean) |
| `TopComb.not_exists_equivariant_chainMap_join` | [Lean file](../../lib/TopComb/LefschetzFixedPoint/JoinChainMaps.lean) | [Audit](../../lib/Audit/CombinatorialDold.lean) |
| `TopComb.PosetMatching.IsGradient.eq_zero_of_map_eq_zero` | [Lean file](../../lib/TopComb/Morse/CriticalChains.lean) | [Audit](../../lib/Audit/CombinatorialDold.lean) |
| `TopComb.PosetMatching.IsGradient.map_criticalChain_apply` | [Lean file](../../lib/TopComb/Morse/CriticalChains.lean) | [Audit](../../lib/Audit/CombinatorialDold.lean) |
| `TopComb.PosetMatching.IsGradient.faceBoundary_sum_criticalChain` | [Lean file](../../lib/TopComb/Morse/CombinatorialConnectivity.lean) | [Audit](../../lib/Audit/CombinatorialDold.lean) |
| `TopComb.IsCombinatoriallyConnected.isAcyclicBelow` | [Lean file](../../lib/TopComb/Morse/CombinatorialConnectivity.lean) | [Audit](../../lib/Audit/CombinatorialDold.lean) |
| `TopComb.PosetMatching.isGradient_iff_isAcyclic` | [Lean file](../../lib/TopComb/Morse/CombinatorialConnectivity.lean) | [Audit](../../lib/Audit/CombinatorialDold.lean) |
| `TopComb.IsFreeSimplicialGComplex.exists_equivariant_chainMap` | [Lean file](../../lib/TopComb/LefschetzFixedPoint/EquivariantChainMaps.lean) | [Audit](../../lib/Audit/CombinatorialDold.lean) |

## Differences from the paper

Theorem 1.3 and Proposition 3.2 are proved for all finite groups with at least two elements in place
of ℤ/p with p prime. The case of ℤ/p in Theorem 1.3 is also a separate theorem.

The definition of combinatorially n-connected complexes has no upper bound for n; in the paper n is
at most the dimension of the complex.

The second complex in Theorem 1.3 may be infinite.

Theorem 1.3 has a proof without subdivisions and joins: an equivariant chain map from the second
complex to the first one is constructed directly, and the Lefschetz number of its composition with
the given map is both 1 and divisible by the order of the group. The paper compares with joins of
copies of ℤ/p and uses Proposition 3.2.

Lemma 3.1 follows from a general computation of the Lefschetz number of chain maps of complexes with
vanishing homology; the paper changes the basis of the chain groups.

Lemmas 3.1 and 3.3 to 3.5 are proved over every commutative ring, and Lemmas 3.3 to 3.5 also for
finite posets.


## Not formalized

- Lemma 2.1 on barycentric subdivisions, which the paper derives from a theorem of Zhukova.
- Propositions 3.6 and 3.7, two steps of the proof in the paper that the formal proof does not use.
- Theorem 1.1, the topological theorem of Dold, which the paper quotes.

## Sources consulted

- arXiv:2612.13068v1 (full text)
