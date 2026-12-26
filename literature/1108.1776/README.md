# Subword complexes, cluster complexes, and generalized multi-associahedra

Cesar Ceballos, Jean-Philippe Labbé, Christian Stump, *Subword complexes, cluster complexes, and
generalized multi-associahedra*, arXiv preprint; journal version doi:10.1007/s10801-013-0437-x
(2011).

Source: arXiv:1108.1776; doi:10.1007/s10801-013-0437-x — https://arxiv.org/abs/1108.1776

Formalized in this collection; the authors of the paper were not involved.

Cluster complexes of finite Coxeter groups as subword complexes, and their generalization with a
parameter k. The description of the cluster complex as a subword complex (Theorem 2.2 and Corollary
2.3), the structure of the multi-cluster complexes, and the case of the symmetric group.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.2 | `TopComb.CoxeterCatalan.IsOrthogonalRep.exists_mem_clusterComplex_iff` | proved | The letters of the word c w₀(c) correspond to the almost positive roots, and the faces of the subword complex for the longest element are the sets of pairwise compatible roots. The initial letters c correspond to the negative simple roots. |
| Theorem 2.2, the compatibility relation | `TopComb.CoxeterCatalan.IsOrthogonalRep.eq_isCompatible_of_recursion` | proved | Compatibility is the only family of relations with the two properties by which the paper defines it. |
| Theorem 2.2, the second property | `TopComb.CoxeterCatalan.IsOrthogonalRep.isCompatible_rotateRoot` | proved | Compatibility for c and for the conjugate of c by an initial letter s correspond to each other under σ_s. |
| Corollary 2.3 | `TopComb.CoxeterCatalan.card_eq_iff_isReduced_multiclusterComplex` | proved | The faces with kn elements are the sets of letters whose complement is a reduced word for the longest element. For k = 1 they are the clusters. |
| Definition 2.5, spheres (A. Knutson, E. Miller) | `TopComb.CoxeterCatalan.isCombinatorialSphere_multiclusterComplex` | proved | The multi-cluster complex is a combinatorial sphere of dimension kn − 1, where n is the number of the simple reflections. |
| Definition 2.5, vertex decomposability (A. Knutson, E. Miller) | `TopComb.CoxeterCatalan.isVertexDecomposable_multiclusterComplex` | proved | The multi-cluster complex is vertex decomposable. |
| Type A, Section 2.4, all k | `TopComb.CoxeterCatalan.exists_multitriangulationComplex_eq_map` | proved-weaker | For the word s₁ s₂ … of the long cycle the multi-cluster complex is the complex of the sets of k-relevant diagonals without k + 1 pairwise crossing ones. |
| Type A, k = 1 | `TopComb.CoxeterCatalan.exists_dissectionComplex_eq_map` | proved-weaker | For k = 1 this is the complex of the dissections of a polygon. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.CoxeterCatalan.IsOrthogonalRep.exists_mem_clusterComplex_iff` | [Lean file](../../lib/TopComb/CoxeterCatalan/ClusterRoots.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |
| `TopComb.CoxeterCatalan.IsOrthogonalRep.eq_isCompatible_of_recursion` | [Lean file](../../lib/TopComb/CoxeterCatalan/Compatibility.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |
| `TopComb.CoxeterCatalan.IsOrthogonalRep.isCompatible_rotateRoot` | [Lean file](../../lib/TopComb/CoxeterCatalan/Compatibility.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |
| `TopComb.CoxeterCatalan.card_eq_iff_isReduced_multiclusterComplex` | [Lean file](../../lib/TopComb/CoxeterCatalan/ClusterComplex.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |
| `TopComb.CoxeterCatalan.isCombinatorialSphere_multiclusterComplex` | [Lean file](../../lib/TopComb/CoxeterCatalan/ClusterComplex.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |
| `TopComb.CoxeterCatalan.isVertexDecomposable_multiclusterComplex` | [Lean file](../../lib/TopComb/CoxeterCatalan/ClusterComplex.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |
| `TopComb.CoxeterCatalan.exists_multitriangulationComplex_eq_map` | [Lean file](../../lib/TopComb/CoxeterCatalan/ClusterTypeA.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |
| `TopComb.CoxeterCatalan.exists_dissectionComplex_eq_map` | [Lean file](../../lib/TopComb/CoxeterCatalan/ClusterTypeA.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |

## Differences from the paper

Compatibility is defined in Lean by the signs of a bilinear form that belongs to the Coxeter
element. The agreement with the definition by recursion is a theorem.

The Coxeter group acts by an orthogonal representation in which the simple roots are unit vectors.
Every finite Coxeter group has such a representation.

Theorem 2.2 gives an explicit formula for the root of each letter. The Lean statement contains the
formula for the initial letters c and the existence of the bijection for the others.

The identification in type A is stated for one Coxeter element, the long cycle.


## Not formalized

- Theorem 2.6: the multi-cluster complexes for all Coxeter elements of a group are isomorphic.
- Theorem 2.7: the characterization by words with the SIN property.
- Theorem 2.10 and Corollaries 2.11 and 2.13: type B and centrally symmetric multitriangulations.
- Theorem 2.15 and Corollary 2.16: every spherical subword complex is a link of a multi-cluster
  complex.
- Theorem 6.1: dihedral groups and cyclic polytopes.
- Theorems 8.8 and 8.10 on the action by rotation and on Auslander–Reiten quivers.

## Sources consulted

- https://arxiv.org/abs/1108.1776v4 (full text; Theorems 2.2, 2.6, 2.7, 2.10, 2.15, 6.1, 8.8 and
  8.10, Corollaries 2.3, 2.11, 2.13 and 2.16, Definition 2.5)
