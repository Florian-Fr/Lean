# Collapsibility of non-cover complexes of graphs

Ilkyoo Choi, Jinha Kim, Boram Park, *Collapsibility of non-cover complexes of graphs*, Electronic
Journal of Combinatorics 27(1), P1.20 (2020).

Source: arXiv:1904.10320 — https://arxiv.org/abs/1904.10320

Formalized in this collection; the authors of the paper were not involved.

The sets of vertices of a graph G that are not vertex covers form the non-cover complex, the
Alexander dual of the independence complex. If G has n vertices, none of them isolated, then this
complex is (n - iγ(G) - 1)-collapsible, where iγ(G) is the independent domination number. This
answers a question of Aharoni. Theorems 1.1 and 1.3, statement (1.1), the Leray property from
Sections 1 and 3, Corollaries 3.1, 3.2 and 3.3, and Example 3.4.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.3 | `TopComb.Leray.isCollapsible_nonCoverComplex` | proved | The non-cover complex of a graph G with n vertices, none of them isolated, is (n - iγ(G) - 1)-collapsible. |
| Corollary 3.1 | `TopComb.Leray.isCollapsible_nonCoverComplex_weak` | proved | The non-cover complex of every graph G with n vertices is (n - iγ_w(G) - 1)-collapsible, where iγ_w(G) is the weak independent domination number. |
| Theorem 1.1 (Chudnovsky; Aharoni and Haxell) | `TopComb.Leray.acyc_indepSets` | proved | For every graph G the reduced homology of the independence complex over a field vanishes in all degrees j with -1 ≤ j ≤ iγ(G) - 2. |
| Statement (1.1) | `TopComb.Leray.acyc_nonCoverComplex` | proved | For every graph G with n vertices the reduced homology of the non-cover complex vanishes in all degrees i ≥ n - iγ(G) - 1. |
| Sections 1 and 3, the Leray property | `TopComb.Leray.isLeray_nonCoverComplex` | proved | The non-cover complex of a graph G with n vertices, none of them isolated, is (n - iγ(G) - 1)-Leray over every commutative ring. |
| Corollary 3.2 | `TopComb.Leray.exists_isRainbow_isVertexCover_of_forall` | proved | Let G be a graph with n vertices, none of them isolated, and let at least n - iγ(G) nonempty sets of vertices be given. If every set that meets all of them and contains one of them is a cover, then there is a rainbow cover. |
| Corollary 3.2 for every graph | `TopComb.Leray.exists_isRainbow_isVertexCover_of_forall_weak` | proved | The same holds for every graph with iγ_w(G) in place of iγ(G). |
| Corollary 3.3 | `TopComb.Leray.exists_isRainbow_isVertexCover` | proved | If G has n vertices, none of them isolated, then any n - iγ(G) or more covers of G have a rainbow cover. |
| Corollary 3.3 for every graph | `TopComb.Leray.exists_isRainbow_isVertexCover_weak` | proved | For every graph G with n vertices any n - iγ_w(G) or more covers have a rainbow cover. |
| Example 3.4, domination number | `TopComb.Leray.indepDominationNumber_cycleGraph` | proved | The independent domination number of the cycle with 3k vertices is k, for k ≥ 1. |
| Example 3.4, rainbow covers | `TopComb.Leray.exists_cover_cycleGraph` | proved | The cycle with 3k vertices has a cover such that 2k - 1 copies of it have no rainbow cover. |
| Topological colorful Helly theorem for collapsible complexes | `TopComb.Leray.IsCollapsible.exists_union_image_mem` | proved | If all sets of representatives of at least d + 1 nonempty sets are faces of a d-collapsible complex, then one of the sets together with some set of representatives is a face. |
| Introduction, Alexander dual | `TopComb.Leray.alexanderDual_indepSets` | proved | The non-cover complex is the combinatorial Alexander dual of the independence complex. |
| Introduction, isolated vertices | `TopComb.Domination.indepDominationNumber_eq_top_iff` | proved | The number iγ(G) is infinite if and only if G has an isolated vertex. |
| Proof of Corollary 3.1 | `TopComb.Domination.weakIndepDominationNumber_eq` | proved | For graphs without isolated vertices the numbers iγ_w(G) and iγ(G) agree. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Leray.isCollapsible_nonCoverComplex` | [Lean file](../../lib/TopComb/Leray/NonCoverComplex.lean) | [Audit](../../lib/Audit/NonCoverComplexes.lean) |
| `TopComb.Leray.isCollapsible_nonCoverComplex_weak` | [Lean file](../../lib/TopComb/Leray/NonCoverComplex.lean) | [Audit](../../lib/Audit/NonCoverComplexes.lean) |
| `TopComb.Leray.acyc_indepSets` | [Lean file](../../lib/TopComb/Leray/NonCoverComplex.lean) | [Audit](../../lib/Audit/NonCoverComplexes.lean) |
| `TopComb.Leray.acyc_nonCoverComplex` | [Lean file](../../lib/TopComb/Leray/NonCoverComplex.lean) | [Audit](../../lib/Audit/NonCoverComplexes.lean) |
| `TopComb.Leray.isLeray_nonCoverComplex` | [Lean file](../../lib/TopComb/Leray/NonCoverComplex.lean) | [Audit](../../lib/Audit/NonCoverComplexes.lean) |
| `TopComb.Leray.exists_isRainbow_isVertexCover_of_forall` | [Lean file](../../lib/TopComb/Leray/RainbowCovers.lean) | [Audit](../../lib/Audit/NonCoverComplexes.lean) |
| `TopComb.Leray.exists_isRainbow_isVertexCover_of_forall_weak` | [Lean file](../../lib/TopComb/Leray/RainbowCovers.lean) | [Audit](../../lib/Audit/NonCoverComplexes.lean) |
| `TopComb.Leray.exists_isRainbow_isVertexCover` | [Lean file](../../lib/TopComb/Leray/RainbowCovers.lean) | [Audit](../../lib/Audit/NonCoverComplexes.lean) |
| `TopComb.Leray.exists_isRainbow_isVertexCover_weak` | [Lean file](../../lib/TopComb/Leray/RainbowCovers.lean) | [Audit](../../lib/Audit/NonCoverComplexes.lean) |
| `TopComb.Leray.indepDominationNumber_cycleGraph` | [Lean file](../../lib/TopComb/Leray/RainbowCovers.lean) | [Audit](../../lib/Audit/NonCoverComplexes.lean) |
| `TopComb.Leray.exists_cover_cycleGraph` | [Lean file](../../lib/TopComb/Leray/RainbowCovers.lean) | [Audit](../../lib/Audit/NonCoverComplexes.lean) |
| `TopComb.Leray.IsCollapsible.exists_union_image_mem` | [Lean file](../../lib/TopComb/Leray/RainbowCovers.lean) | [Audit](../../lib/Audit/NonCoverComplexes.lean) |
| `TopComb.Leray.alexanderDual_indepSets` | [Lean file](../../lib/TopComb/Leray/NonCoverComplex.lean) | [Audit](../../lib/Audit/NonCoverComplexes.lean) |
| `TopComb.Domination.indepDominationNumber_eq_top_iff` | [Lean file](../../lib/TopComb/Combinatorics/IndependentDomination.lean) | [Audit](../../lib/Audit/NonCoverComplexes.lean) |
| `TopComb.Domination.weakIndepDominationNumber_eq` | [Lean file](../../lib/TopComb/Combinatorics/IndependentDomination.lean) | [Audit](../../lib/Audit/NonCoverComplexes.lean) |

## Differences from the paper

In Corollary 3.2 the sets are assumed to be nonempty. This condition is needed: for a single edge
and one empty set the conditions of the corollary hold, but there is no rainbow cover.

Corollaries 3.2 and 3.3 are stated for graphs without isolated vertices, since iγ(G) is infinite
otherwise. Versions with iγ_w(G) hold for every graph.

The number of sets in Corollaries 3.2 and 3.3 is at least n - iγ(G) in place of exactly n - iγ(G).

For graphs without edges the number n - iγ_w(G) - 1 is replaced by 0. The non-cover complex is then
the void complex.

The paper has homology over the rational numbers. Statement (1.1) and the Leray property are proved
over every commutative ring, and Theorem 1.1 over every field.

The paper cites Theorem 1.1 and derives statement (1.1) from it by Alexander duality. Here both
follow from the theorem on collapsibility.

Corollary 3.1 is proved first, and Theorem 1.3 follows from it. The order of the facets is less
specific than in the paper, and Claims 2.2 and 2.3 are replaced by a direct argument.

Example 3.4 includes the triangle, k = 1. The statement does not say that the cover induces a
matching with k edges.


## Not formalized

- Theorem 2.1, on minimal exclusion sequences, which the paper cites, is part of the library but not
  listed here.
- Claims 2.2 and 2.3 are not stated separately.
- The remarks on the literature, among them the fact that a d-Leray complex need not be
  d-collapsible.

## Sources consulted

- arXiv:1904.10320v1 (full text)
