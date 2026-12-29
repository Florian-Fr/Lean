# Keller's cube-tiling conjecture is false in high dimensions

Jeffrey C. Lagarias, Peter W. Shor, *Keller's cube-tiling conjecture is false in high dimensions*,
Bulletin of the American Mathematical Society (N.S.) 27 (1992), 279–283.

Source: arXiv:math/9210222 — https://arxiv.org/abs/math/9210222

Formalized in this collection; the authors of the paper were not involved.

For every n ≥ 10 there is a tiling of n-dimensional space by unit cubes in which no two cubes have a
complete facet in common. For n = 10 and n = 12 there are such tilings with centers in (1/2)Z^n and
period lattice 2Z^n. The main result for all n ≥ 10, Theorem A and the criterion of Corrádi and
Szabó.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Main result | `TopComb.CubeTilings.exists_isCubeTiling_noCommonFacet` | proved | For every n ≥ 10 there is a tiling of n-dimensional space by unit cubes such that no two cubes have a complete facet in common. |
| Theorem A | `TopComb.CubeTilings.exists_periodic_tiling` | proved | For n = 10 and n = 12 there is such a tiling for which all centers are in (1/2)Z^n and the lattice of the periods is 2Z^n. |
| Section 1, layers | `TopComb.CubeTilings.exists_isCubeTiling_succ` | proved | A tiling without two cubes with a common facet in a dimension n ≥ 1 gives such a tiling in the dimension n + 1. |
| Section 2, criterion of Corrádi and Szabó | `TopComb.CubeTilings.exists_tiling_iff_exists_isNClique` | proved | A tiling with centers in (1/2)Z^n that is invariant under 2Z^n and has no two cubes with a common facet exists if and only if the graph G*_n has a clique with 2^n elements. |
| Section 2, tilings and the graph G_n | `TopComb.CubeTilings.isCubeTiling_halfIntegerSet_iff` | proved | A set of vectors in {0, 1, 2, 3}^n describes a tiling if and only if it is a clique with 2^n elements in the graph G_n. |
| Section 2, the graph G*_n | `TopComb.CubeTilings.noCommonFacet_halfIntegerSet_iff` | proved | A set of vectors describes a tiling without common facets if and only if it is a clique with 2^n elements in the graph G*_n. |
| Section 2, size of cliques | `TopComb.CubeTilings.card_le_of_isClique` | proved | A clique in the graph G_n has at most 2^n elements. |
| Claim in the proof of Theorem A | `TopComb.CubeTilings.isClique_substitution` | proved | The substitution of blocks for the symbols in a table gives a clique if the blocks and the table satisfy the stated conditions. |
| Proof of Theorem A, n = 10 | `TopComb.CubeTilings.exists_isNClique_ten` | proved | The graph G*_10 has a clique with 2^10 elements that is not invariant under any translation except the identity. |
| Proof of Theorem A, n = 12 | `TopComb.CubeTilings.exists_isNClique_twelve` | proved | The graph G*_12 has a clique with 2^12 elements that is not invariant under any translation except the identity. |
| Cubes with a common facet | `TopComb.CubeTilings.haveCommonFacet_iff` | proved | Two different unit cubes have a complete facet in common if and only if their centers differ by one in one coordinate and agree in the others. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.CubeTilings.exists_isCubeTiling_noCommonFacet` | [Lean file](../../lib/TopComb/CubeTilings/HighDimensions.lean) | [Audit](../../lib/Audit/KellerCubeTilings.lean) |
| `TopComb.CubeTilings.exists_periodic_tiling` | [Lean file](../../lib/TopComb/CubeTilings/HighDimensions.lean) | [Audit](../../lib/Audit/KellerCubeTilings.lean) |
| `TopComb.CubeTilings.exists_isCubeTiling_succ` | [Lean file](../../lib/TopComb/CubeTilings/HighDimensions.lean) | [Audit](../../lib/Audit/KellerCubeTilings.lean) |
| `TopComb.CubeTilings.exists_tiling_iff_exists_isNClique` | [Lean file](../../lib/TopComb/CubeTilings/KellerGraph.lean) | [Audit](../../lib/Audit/KellerCubeTilings.lean) |
| `TopComb.CubeTilings.isCubeTiling_halfIntegerSet_iff` | [Lean file](../../lib/TopComb/CubeTilings/KellerGraph.lean) | [Audit](../../lib/Audit/KellerCubeTilings.lean) |
| `TopComb.CubeTilings.noCommonFacet_halfIntegerSet_iff` | [Lean file](../../lib/TopComb/CubeTilings/KellerGraph.lean) | [Audit](../../lib/Audit/KellerCubeTilings.lean) |
| `TopComb.CubeTilings.card_le_of_isClique` | [Lean file](../../lib/TopComb/CubeTilings/KellerGraph.lean) | [Audit](../../lib/Audit/KellerCubeTilings.lean) |
| `TopComb.CubeTilings.isClique_substitution` | [Lean file](../../lib/TopComb/CubeTilings/BlockSubstitution.lean) | [Audit](../../lib/Audit/KellerCubeTilings.lean) |
| `TopComb.CubeTilings.exists_isNClique_ten` | [Lean file](../../lib/TopComb/CubeTilings/BlockSubstitution.lean) | [Audit](../../lib/Audit/KellerCubeTilings.lean) |
| `TopComb.CubeTilings.exists_isNClique_twelve` | [Lean file](../../lib/TopComb/CubeTilings/BlockSubstitution.lean) | [Audit](../../lib/Audit/KellerCubeTilings.lean) |
| `TopComb.CubeTilings.haveCommonFacet_iff` | [Lean file](../../lib/TopComb/CubeTilings/KellerGraph.lean) | [Audit](../../lib/Audit/KellerCubeTilings.lean) |

## Differences from the paper

The conditions on the blocks are verified by a finite computation in the kernel of Lean, for the
tables printed in the paper.

The statement that the period lattice is exactly 2Z^n is proved with a lemma on translations of a
block substitution, which is not in the paper.

The bound for the size of the cliques is proved by an injective map to the subsets of the
coordinates. The perfection of the cycle with four vertices is not used.


## Not formalized

- The remarks of Section 3 on computer searches in the dimension seven and on common faces of lower
  dimension are not formalized.
- The group of automorphisms of the two graphs is not formalized.

## Sources consulted

- arXiv:math/9210222v1 (full text)
