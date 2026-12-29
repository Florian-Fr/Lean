# The Betti Number of the Independence Complex of Ternary Graphs

Wentao Zhang, Hehui Wu, *The Betti Number of the Independence Complex of Ternary Graphs*, arXiv
(2020).

Source: arXiv:2011.10939 — https://arxiv.org/abs/2011.10939

Formalized in this collection; the authors of the paper were not involved.

A graph is ternary if it has no induced cycle of length divisible by three. The paper proves a
conjecture of Kalai and Meshulam: the reduced Betti numbers of the independence complex of a ternary
graph have a sum of at most 1. This contains the theorem of Chudnovsky, Scott, Seymour and Spirkl
that the numbers of independent sets of even and of odd size differ by at most 1. Theorems 1.1 and
1.2, the Betti numbers of cycles of length divisible by three, and the characterizations of the
minimal graphs and the minimal flag complexes with total Betti number 2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.TernaryGraphs.betti_le_one` | proved | For a graph without induced cycles of length divisible by three, the independence complex of every induced subgraph has reduced Betti numbers of sum at most 1, over every field. |
| Theorem 1.2, graph without vertices | `TopComb.TernaryGraphs.betti_printed` | proved | The same bound with the value −1 for the graph without vertices, as in Section 1 of the paper. |
| Theorem 1.2, structure of the homology | `TopComb.TernaryGraphs.good_of_ternary` | proved | For every induced subgraph the reduced homology of the independence complex is zero outside at most one degree, and the alternating sum over the independent sets has absolute value at most 1. |
| Theorem 1.1 | `TopComb.TernaryGraphs.alternating_sum` | proved | For a graph without induced cycles of length divisible by three, the numbers of independent sets of even and of odd size differ by at most 1. |
| Section 1, cycles of length 3k | `TopComb.TernaryGraphs.RingSet.betti_eq_two` | proved | The reduced Betti numbers of the independence complex of a cycle of length divisible by three have the sum 2. |
| Section 1, ternary graphs | `TopComb.TernaryGraphs.ternary_iff` | proved | A graph has no induced cycle of length divisible by three if and only if the bound of Theorem 1.2 holds for all its induced subgraphs. |
| Section 3, minimal graphs | `TopComb.TernaryGraphs.minimal_iff` | proved | A graph has total reduced Betti number 2 and all its proper induced subgraphs have at most 1 if and only if it is a cycle of length divisible by three. |
| Section 1, flag complexes | `TopComb.TernaryGraphs.minimal_flag_iff` | proved | The minimal flag complexes with total reduced Betti number 2 are the clique complexes of the complements of cycles of length divisible by three. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.TernaryGraphs.betti_le_one` | [Lean file](../../lib/TopComb/TernaryGraphs/Bound.lean) | [Audit](../../lib/Audit/TernaryGraphs.lean) |
| `TopComb.TernaryGraphs.betti_printed` | [Lean file](../../lib/TopComb/TernaryGraphs/Bound.lean) | [Audit](../../lib/Audit/TernaryGraphs.lean) |
| `TopComb.TernaryGraphs.good_of_ternary` | [Lean file](../../lib/TopComb/TernaryGraphs/Bound.lean) | [Audit](../../lib/Audit/TernaryGraphs.lean) |
| `TopComb.TernaryGraphs.alternating_sum` | [Lean file](../../lib/TopComb/TernaryGraphs/Bound.lean) | [Audit](../../lib/Audit/TernaryGraphs.lean) |
| `TopComb.TernaryGraphs.RingSet.betti_eq_two` | [Lean file](../../lib/TopComb/TernaryGraphs/CycleHomology.lean) | [Audit](../../lib/Audit/TernaryGraphs.lean) |
| `TopComb.TernaryGraphs.ternary_iff` | [Lean file](../../lib/TopComb/TernaryGraphs/Minimal.lean) | [Audit](../../lib/Audit/TernaryGraphs.lean) |
| `TopComb.TernaryGraphs.minimal_iff` | [Lean file](../../lib/TopComb/TernaryGraphs/Minimal.lean) | [Audit](../../lib/Audit/TernaryGraphs.lean) |
| `TopComb.TernaryGraphs.minimal_flag_iff` | [Lean file](../../lib/TopComb/TernaryGraphs/Minimal.lean) | [Audit](../../lib/Audit/TernaryGraphs.lean) |

## Differences from the paper

The homology has coefficients in an arbitrary field. The case of the rational numbers gives the
Betti numbers of the paper.

In Section 3 the degree d(X|Y) is the symbol * for vanishing homology if X is not independent, as in
the proofs of Lemmas 3.1 and 3.7. The definition in the text has the value 0 at this place. With the
value 0, two adjacent vertices u and v of a cycle of length 6 would give the triple (0, 0, 0) for X
= {u}, which is not one of the four patterns of Lemma 3.1.

Lemma 3.1 is proved with vanishing theorems for links and deletions and with the alternating sums
over faces. The paper uses a formula for the ranks in the Mayer–Vietoris sequence.

Claim 3.3 is replaced by the statement that the degrees of the first links and deletions agree along
edges. This is enough for the rest of the proof.

In the characterization of the minimal graphs the total Betti number is equal to 2. The paper
assumes that it is at least 2 and shows in Claim 3.3 that it is 2.

The last step of the proof, that there are exactly three classes and a cyclic orientation, is
written out.


## Not formalized

- Theorem 1.3 on graphs without cycles of length divisible by three, which the paper cites.
- The rank formula for general Mayer–Vietoris sequences in Section 2.
- The remarks on homotopy types and on related conjectures.

## Sources consulted

- arXiv:2011.10939v3 (full text)
