# Large blow-ups of uniform hypergraphs

Dhruv Mubayi, *Large blow-ups of uniform hypergraphs*, preprint (2026).

Source: arXiv:2611.33108 — https://arxiv.org/abs/2611.33108

Formalized in this collection; the authors of the paper were not involved.

Let H be a fixed k-uniform hypergraph on h vertices, k ≥ 2, and let a > 0. A k-uniform hypergraph
with n vertices and at least a·n^h copies of H contains a blow-up of H in which every vertex is
replaced by at least b·(log n)^(1/(k−1)) vertices, where b > 0 depends only on H and a. For complete
hypergraphs this proves a conjecture of Bollobás, Erdős and Simonovits. Theorem 1, Corollary 2 and
Lemma 4, together with the form of Theorem 1 for hypergraphs with given vertex classes.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.TopologicalPach.exists_clique_blowup` | proved | Fix h ≥ k ≥ 2 and δ > 0. There is c > 0 such that a hypergraph on n ≥ 1 vertices with at least δ·n^h injective maps of an h-set that send all k-subsets to edges contains disjoint sets P₁, …, P_h of the same size t ≥ c·(log n)^(1/(k−1)), such that for every choice of one vertex from each set all k-subsets of the chosen vertices are edges. |
| Corollary 2 | `TopComb.TopologicalPach.exists_hypergraph_blowup` | proved | The same for every k-uniform hypergraph H on h ≥ 1 vertices in place of the complete one: the copies of H are given by injective maps that send edges to edges, and the blow-up of H has disjoint parts of the same size. |
| Section 3, vertex classes | `TopComb.TopologicalPach.exists_partite_clique_blowup` | proved | Let the hypergraph have h classes with n vertices each. If at least δ·n^h transversals are cliques, then there are t ≥ c·(log n)^(1/(k−1)) vertices in each class such that all transversals of these are cliques. |
| Lemma 4 | `TopComb.TopologicalPach.log_full_pattern_ge` | proved | The logarithm of the density of the full pattern is at least −(log Q)/p, where Q is the number of patterns and p the density of the family of tuples. |
| Section 3, tests on k coordinates | `TopComb.TopologicalPach.exists_injective_projection_box` | proved | The same bound for every family of h-tuples that is given by a fixed finite number of conditions on k coordinates each. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.TopologicalPach.exists_clique_blowup` | [Lean file](../../lib/TopComb/TopologicalPach/HypergraphBlowup.lean) | [Audit](../../lib/Audit/PachBlowup.lean) |
| `TopComb.TopologicalPach.exists_hypergraph_blowup` | [Lean file](../../lib/TopComb/TopologicalPach/HypergraphBlowup.lean) | [Audit](../../lib/Audit/PachBlowup.lean) |
| `TopComb.TopologicalPach.exists_partite_clique_blowup` | [Lean file](../../lib/TopComb/TopologicalPach/Blowup.lean) | [Audit](../../lib/Audit/PachBlowup.lean) |
| `TopComb.TopologicalPach.log_full_pattern_ge` | [Lean file](../../lib/TopComb/TopologicalPach/PatternEntropy.lean) | [Audit](../../lib/Audit/PachBlowup.lean) |
| `TopComb.TopologicalPach.exists_injective_projection_box` | [Lean file](../../lib/TopComb/TopologicalPach/Blowup.lean) | [Audit](../../lib/Audit/PachBlowup.lean) |

## Differences from the paper

The hypotheses count injective maps that send edges to edges. A copy of H corresponds to as many
such maps as H has automorphisms, so a lower bound for the number of copies in the sense of the
paper implies the formal hypothesis.

The formal bounds use natural logarithms and hold for all n ≥ 1. The paper has logarithms to base
two and sufficiently large n. This only changes the constant.

The proof of Lemma 4 and of the bound for vertex classes follows the paper. The formal proof applies
the bound to h copies of the whole vertex set and then finds disjoint parts with the marriage
theorem, where the paper first divides the vertex set into classes. Corollary 2 is proved in the
same way as Theorem 1, and the paper derives it from Theorem 1.


## Not formalized

- Corollary 3 on the Ramsey function of Erdős and its order of magnitude.
- The statement that the exponent 1/(k − 1) is best possible, the consequences for colorings of the
  k-subsets of a set, and the other applications in the last section.

## Sources consulted

- arXiv:2611.33108v1 (full text)
