# A new lower bound for the chromatic number of general Kneser hypergraphs

Roya Abyazi Sani, Meysam Alishahi, *A new lower bound for the chromatic number of general Kneser
hypergraphs*, European Journal of Combinatorics (2018).

Source: arXiv:1704.07052 — https://arxiv.org/abs/1704.07052

Formalized in this collection; the authors of the paper were not involved.

The vertices of the general Kneser hypergraph of a hypergraph H are the edges of H, and r pairwise
disjoint edges form an edge. Its chromatic number is bounded from below by the number of vertices of
H that must be removed so that the rest has a proper coloring with r colors and classes of nearly
equal size. This improves bounds of Dol’nikov, Kříž and Ziegler, which do not take the sizes of the
classes into account. For prime r every proper coloring contains large parts in which all colors are
distinct. Theorems 1, 2 and 3, Lemma 4, and hypergraphs for which the new bound is arbitrarily
larger than the earlier ones.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.EquitableKneser.familyChromatic_bound` | proved | For every hypergraph H with nonempty edges and every r ≥ 2 the chromatic number of the general Kneser hypergraph is at least ⌈ecd^r(H)/(r−1)⌉, where ecd^r(H) is the equitable colorability defect. |
| Theorem 2, for parts that may overlap | `TopComb.EquitableKneser.colorful_parts` | proved | Let p be a prime number and let all multiplicities be less than p. For every proper coloring of the s-disjoint Kneser hypergraph there are p sets of edges of H with total size ecd_s^p(H) and with sizes that differ by at most one. Every choice of one edge from each set is an edge of the Kneser hypergraph, and the colors in each set are distinct. If all multiplicities are 1, the sets are pairwise disjoint. |
| Theorem 2, common support | `TopComb.EquitableKneser.rainbow_support` | proved | The p sets of edges can be chosen inside p sets of vertices such that every vertex x lies in at most s(x) of them. |
| Theorem 3 for prime numbers | `TopComb.EquitableKneser.prime_bound` | proved | If r = p is prime and all multiplicities are less than p, then ecd_s^p(H) is at most p − 1 times the number of colors. |
| Theorem 3 | `TopComb.EquitableKneser.chromatic_bound` | proved | If all multiplicities are less than the largest prime factor of r ≥ 2, then the chromatic number of the s-disjoint Kneser hypergraph is at least ⌈ecd_s^r(H)/(r−1)⌉. |
| Theorem 3, any prime factor | `TopComb.EquitableKneser.defect_le_mul` | proved | The same bound holds if some prime factor of r is larger than all multiplicities. |
| Lemma 4 | `TopComb.EquitableKneser.defect_product` | proved | For numbers p and q ≥ 2 let T be the hypergraph of all vertex sets U with ecd^q(H[U]) > t. Then ecd_s^(pq)(H) is at most ecd_s^p(T) + pt. |
| Section 3, comparison with the bound of Ziegler | `TopComb.EquitableKneser.compare_bounds` | proved | The bound of Theorem 3 is at least the bound with the s-disjoint colorability defect. |
| Section 3, arbitrarily large differences | `TopComb.EquitableKneser.unbounded_gap` | proved | For r ≥ 4 and every t there is a hypergraph for which ⌈ecd^r/(r−1)⌉ is at least t, while the colorability defect is 0 and the bound with the alternation number is 0. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.EquitableKneser.familyChromatic_bound` | [Lean file](../../lib/TopComb/EquitableKneser/Chromatic.lean) | [Audit](../../lib/Audit/EquitableKneser.lean) |
| `TopComb.EquitableKneser.colorful_parts` | [Lean file](../../lib/TopComb/EquitableKneser/Parts.lean) | [Audit](../../lib/Audit/EquitableKneser.lean) |
| `TopComb.EquitableKneser.rainbow_support` | [Lean file](../../lib/TopComb/EquitableKneser/Prime.lean) | [Audit](../../lib/Audit/EquitableKneser.lean) |
| `TopComb.EquitableKneser.prime_bound` | [Lean file](../../lib/TopComb/EquitableKneser/Parts.lean) | [Audit](../../lib/Audit/EquitableKneser.lean) |
| `TopComb.EquitableKneser.chromatic_bound` | [Lean file](../../lib/TopComb/EquitableKneser/Chromatic.lean) | [Audit](../../lib/Audit/EquitableKneser.lean) |
| `TopComb.EquitableKneser.defect_le_mul` | [Lean file](../../lib/TopComb/EquitableKneser/Reduction.lean) | [Audit](../../lib/Audit/EquitableKneser.lean) |
| `TopComb.EquitableKneser.defect_product` | [Lean file](../../lib/TopComb/EquitableKneser/Product.lean) | [Audit](../../lib/Audit/EquitableKneser.lean) |
| `TopComb.EquitableKneser.compare_bounds` | [Lean file](../../lib/TopComb/EquitableKneser/Comparison.lean) | [Audit](../../lib/Audit/EquitableKneser.lean) |
| `TopComb.EquitableKneser.unbounded_gap` | [Lean file](../../lib/TopComb/EquitableKneser/Gap.lean) | [Audit](../../lib/Audit/EquitableKneser.lean) |

## Differences from the paper

In Theorem 2 the sets V_1, …, V_p need not be disjoint if some multiplicity is larger than 1. The
paper says that the vertex set of a subhypergraph is partitioned into these parts, and the parts
constructed in its proof may have common elements. For the three singletons in a set of three
elements, p = 3 and all multiplicities 2, the total size is 6, and the Kneser hypergraph has three
vertices.

The multiplicities may be 0. The edges of the hypergraph are nonempty, as in the paper.

The proof of Theorem 2 follows the paper. The formal proof uses a deleted join of a simplex, with
one vertex for each copy of a vertex of the hypergraph, in place of the join of skeleta of
simplices. The numbers in the labels are those of the paper. The group elements are given by an
explicit formula, where the paper chooses equivariant maps.

In Lemma 4 the sets in each block are made smaller before they are combined, so that the sizes in
different blocks differ by at most one. The paper combines the sets without this step.

Theorem 3 is derived from the case of prime numbers by induction on r with Lemma 4, as in the paper.

Complete bipartite graphs with one large side show that the differences can be arbitrarily large.
The paper uses complete r-partite graphs and the hypergraphs H(n, k, a) of the k-element subsets of
[n] that are not contained in the last a elements.


## Not formalized

- Corollary 9 and Proposition 12, which determine the chromatic number for the hypergraphs H(n, k,
  a) in some cases, and the bounds in Lemma 7. This includes the formula after Example 1.
- Proposition 6 on complete r-partite graphs. It shows for every r ≥ 2 that the difference to the
  colorability defect can be arbitrarily large.
- Observation 8 and Lemma 10 with formulas and bounds for the defects and the alternation number of
  H(n, k, a), and Observation 11 for these hypergraphs.
- The examples for which the bound with the alternation number is larger, and Proposition 14 on the
  computational complexity of the equitable colorability defect.
- Conjecture 13.

## Sources consulted

- arXiv:1704.07052v2 (full text)
