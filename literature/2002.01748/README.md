# On some topological and combinatorial lower bounds on the chromatic number of Kneser type hypergraphs

Soheil Azarpendar, Amir Jafari, *On some topological and combinatorial lower bounds on the chromatic
number of Kneser type hypergraphs*, Journal of Combinatorial Theory, Series B 146 (2021), 372–381.

Source: arXiv:2002.01748 — https://arxiv.org/abs/2002.01748

Formalized in this collection; the authors of the paper were not involved.

Partition [n] into classes with at most r elements. The r-uniform Kneser hypergraph of the k-subsets
with at most one element in each class has chromatic number ⌈(n - r(k-1))/(r-1)⌉ if n ≥ rk. This
implies the lower bound of Sarkaria for Kneser hypergraphs whose hyperedges have bounded
multiplicities. Theorems 1.1 and 3.2, Corollaries 1.1 and 1.2, Remark 1.1, Lemmas 3.1 and 3.4, and
the upper bound of Section 1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.hypergraphChromaticNumber_transversalKneserHypergraph` | proved | For n ≥ rk, r ≥ 2 and a partition of [n] into classes with at most r elements, the hypergraph of the k-subsets with at most one element in each class, with the sets of r pairwise disjoint k-subsets as hyperedges, has chromatic number ⌈(n - r(k-1))/(r-1)⌉. |
| Corollary 1.1 | `TopComb.le_hypergraphChromaticNumber_multiplicityKneserHypergraph` | proved | If s_i ≤ r for all i and s_1 + ... + s_n ≥ rk, then the hypergraph of the k-subsets of [n], in which a hyperedge is a multiset of r subsets that contains each i at most s_i times, has chromatic number at least ⌈(s_1 + ... + s_n - r(k-1))/(r-1)⌉. |
| Section 1, footnote on the values r | `TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_eq_top` | proved | If at least k of the numbers s_i are at least r, then the chromatic number of this hypergraph is infinite. |
| Section 1, the coloring of Erdős | `TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_le` | proved | If [n] is divided into m + 1 parts such that the sum of the s_i is less than rk in the first part and less than r in every other part, then the chromatic number is at most m + 1. |
| Corollary 1.2 | `TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_const` | proved | If all s_i are equal to a divisor s of r - 1 and ns ≥ rk, then the chromatic number is ⌈(ns - r(k-1))/(r-1)⌉. |
| Remark 1.1 | `TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_one_or_pred` | proved | If the first rk - 1 numbers s_i are 1 and the others are r - 1, then the chromatic number is n - rk + 2. |
| Lemma 3.1 | `TopComb.ExactTuples.exists_exact_tuple` | proved | For s_i ≤ r there are r sets with at least k elements such that each i lies in exactly s_i of them if and only if s_1 + ... + s_n ≥ rk. |
| Lemma 3.4 | `TopComb.ExactTuples.nonempty_homotopyEquiv_update` | proved | If I has at least k elements, then the complex of the tuples whose chosen coordinate contains I is homotopy equivalent to the complex of the tuples whose chosen coordinate is I. |
| Theorem 3.2 | `TopComb.ExactTuples.connGE_exactTupleComplex` | proved | The complex of the r-tuples of sets with at least k elements in which each i lies in exactly s_i sets is (s_1 + ... + s_n - rk - 1)-connected. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.hypergraphChromaticNumber_transversalKneserHypergraph` | [Lean file](../../lib/TopComb/Kneser/TransversalChromatic.lean) | [Audit](../../lib/Audit/TransversalKneserHypergraphs.lean) |
| `TopComb.le_hypergraphChromaticNumber_multiplicityKneserHypergraph` | [Lean file](../../lib/TopComb/Kneser/TransversalChromatic.lean) | [Audit](../../lib/Audit/TransversalKneserHypergraphs.lean) |
| `TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_eq_top` | [Lean file](../../lib/TopComb/Kneser/TransversalChromatic.lean) | [Audit](../../lib/Audit/TransversalKneserHypergraphs.lean) |
| `TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_le` | [Lean file](../../lib/TopComb/Kneser/TransversalChromatic.lean) | [Audit](../../lib/Audit/TransversalKneserHypergraphs.lean) |
| `TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_const` | [Lean file](../../lib/TopComb/Kneser/TransversalChromatic.lean) | [Audit](../../lib/Audit/TransversalKneserHypergraphs.lean) |
| `TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_one_or_pred` | [Lean file](../../lib/TopComb/Kneser/TransversalChromatic.lean) | [Audit](../../lib/Audit/TransversalKneserHypergraphs.lean) |
| `TopComb.ExactTuples.exists_exact_tuple` | [Lean file](../../lib/TopComb/Kneser/ExactTuples.lean) | [Audit](../../lib/Audit/TransversalKneserHypergraphs.lean) |
| `TopComb.ExactTuples.nonempty_homotopyEquiv_update` | [Lean file](../../lib/TopComb/Kneser/ExactTuples.lean) | [Audit](../../lib/Audit/TransversalKneserHypergraphs.lean) |
| `TopComb.ExactTuples.connGE_exactTupleComplex` | [Lean file](../../lib/TopComb/Kneser/ExactTuples.lean) | [Audit](../../lib/Audit/TransversalKneserHypergraphs.lean) |

## Differences from the paper

The condition k ≥ 1 is stated in the results on chromatic numbers.

The classes of the partition are the fibers of a map on [n].

In the lower bound for a prime number r, an equivariant monotone map to a finite poset with a free
action takes the place of the map in the ℤ_p-Tucker lemma. The step from r₁ and r₂ to r₁r₂ is proved
directly and not quoted.

In Lemma 3.4 some of the coordinates may be fixed, so that the induction on r in the proof of
Theorem 3.2 becomes an induction on the number of free coordinates.


## Not formalized

- Lemma 2.1, the ℤ_p-Tucker lemma of Ziegler and Meunier, and Theorems 2.1, 2.2 and 3.1, which the
  paper quotes from the literature.
- Lemma 3.2 on the maximal nerve of the complex K_s(n,k_1,…,k_r). The second proof of Corollary 1.1
  for prime numbers r, which combines Lemma 3.2 with Theorems 3.1 and 3.2, is not carried out.
  Corollary 1.1 is proved by the first proof.

## Sources consulted

- arXiv:2002.01748v3 (full text)
