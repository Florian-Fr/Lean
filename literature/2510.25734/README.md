# Ramsey numbers in Kneser graphs

Emily Heath, Grace McCourt, Alex Parker, Coy Schwieder, Shira Zerbib, *Ramsey numbers in Kneser
graphs*, preprint (2025).

Source: arXiv:2510.25734 — https://arxiv.org/abs/2510.25734

Formalized in this collection; the authors of the paper were not involved.

The vertices of the Kneser graph KG(n, r) are the r-element subsets of n points, and two of them are
adjacent if they are disjoint. The Kneser Ramsey number is the least n such that every red/blue
coloring of the edges of KG(n, r) has a red clique with s vertices or a blue clique with t vertices.
The paper proves upper and lower bounds in terms of ordinary Ramsey numbers. It also gives partial
answers to a question of Holmsen, Hrusak and Roldán-Pensado on monochromatic triangles without a
common point and a lower bound in a problem of Pálvölgyi on induced Kneser graphs. Theorems 5 to 9,
11, 14, 16 and 21, Propositions 10, 17 and 19, Corollary 20 and the bounds in Section 1. The theorem
of Alon, Frankl and Lovász (Theorem 15) and the theorem of Bollobás on set pairs (Theorem 18), which
the paper cites, are proved as well. The computational results, in particular Theorem 12, are not
formalized.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Section 1, existence of the Kneser Ramsey numbers | `TopComb.KneserRamsey.exists_forces` | proved | For every r and every finite list of clique sizes there is an n such that every edge coloring of KG(n, r) has a monochromatic clique of the prescribed size in some color. |
| Section 1, existence of the Ramsey numbers | `TopComb.KneserRamsey.exists_completeForces` | proved | The same holds for the complete graphs, for any finite number of colors. |
| Section 1, r = 1 | `TopComb.KneserRamsey.kneserRamsey_one` | proved | For r = 1 the Kneser Ramsey number is the ordinary Ramsey number. |
| Section 1, symmetry | `TopComb.KneserRamsey.kneserRamsey_comm` | proved | The Kneser Ramsey number is symmetric in s and t. |
| Section 1, upper bound | `TopComb.KneserRamsey.kneserRamsey_le_mul` | proved | The Kneser Ramsey number is at most r R(s, t). |
| Section 1, lower bound | `TopComb.KneserRamsey.mul_max_le_kneserRamsey` | proved | The Kneser Ramsey number is at least r max(s, t) for s, t ≥ 2. |
| Theorem 5 | `TopComb.KneserRamsey.exists_monochromatic_triangle_empty_inter` | proved | Let k ≥ 12 be divisible by 6. In every red/blue edge coloring of the complete graph on the k-subsets of 7k/3 points there are three different k-sets that form a monochromatic triangle and have no common point. |
| Theorem 6 | `TopComb.KneserRamsey.exists_triangle_of_density` | proved | For every rational number 0 < α < 1/4 there are arbitrarily large n such that αn is a positive integer and every red/blue edge coloring of KG(n, αn) has a monochromatic triangle. |
| Theorem 16 | `TopComb.KneserRamsey.exists_forces_of_density` | proved | Let s, t ≥ 3 and M = R(s − 1, t) ≥ R(s, t − 1). For every rational number 0 < α < 1/(M + 1) there are arbitrarily large n such that αn is a positive integer and every red/blue edge coloring of KG(n, αn) has a red clique with s vertices or a blue clique with t vertices. |
| Theorem 7 | `TopComb.KneserRamsey.kneserRamsey_le_neighbors` | proved | For s, t ≥ 3 with M = R(s − 1, t) ≥ m = R(s, t − 1) the Kneser Ramsey number is at most (M + 1)r + m − 1. |
| Theorem 7, equal clique sizes | `TopComb.KneserRamsey.kneserRamsey_diag_le` | proved | For s = t ≥ 3 the bound is (R(s, s − 1) + 1)r + R(s, s − 1) − 1. |
| Theorem 8 | `TopComb.KneserRamsey.kneserRamsey_pred_le` | proved | For s ≥ 4 and the clique sizes s − 1 and s the Kneser Ramsey number is at most rR(s − 2, s) + 2(R(s − 2, s − 1) − 1) + 2r. |
| Theorem 9 | `TopComb.KneserRamsey.kneserRamsey_three_le` | proved | For t ≥ 5 and the clique sizes 3 and t the Kneser Ramsey number is at most rR(3, t − 2) + 2r + 2t − 3. |
| Proposition 10 | `TopComb.KneserRamsey.ramsey_add_le_kneserRamsey` | proved | For r ≥ 1 and s, t ≥ 2 the Kneser Ramsey number is at least R(s, t) + 2r − 2. |
| Theorem 11 | `TopComb.KneserRamsey.triangle_lower` | proved | For triangles in both colors the Kneser Ramsey number is at least 3r + 2. |
| Theorem 14 | `TopComb.KneserRamsey.hyperRamsey_le_of_palvolgyiForces` | proved | If every red/blue edge coloring of KG(N, r) has a red induced KG(3r, r) or a blue triangle, then N is at least the Ramsey number for 3r points in both colors in complete r-uniform hypergraphs. |
| Theorem 14, coloring | `TopComb.KneserRamsey.exists_coloring_of_hyperRamsey_pred` | proved | For r > 1 and n one less than this hypergraph Ramsey number there is a red/blue edge coloring of KG(n, r) without a red induced KG(3r, r) and without a blue triangle. |
| Section 1, existence of the hypergraph Ramsey numbers | `TopComb.KneserRamsey.exists_hyperForces` | proved | For all r and s there is an n such that every red/blue coloring of the r-subsets of n points has s points whose r-subsets all have the same color. |
| Theorem 15 (Alon, Frankl and Lovász) | `TopComb.exists_disjoint_of_color` | proved | If the r-subsets of n points are colored, k is the largest of the numbers assigned to the colors, and n is at least kr plus the sum of the other numbers minus one each, then some color class contains as many pairwise disjoint sets as the number assigned to it. |
| Proposition 17 | `TopComb.KneserRamsey.image_kneserGraph_two_mul` | proved | The vertices of every induced subgraph of KG(n, r) that is isomorphic to KG(2r, r) are the r-subsets of a set with 2r points. |
| Theorem 18 (Bollobás), inequality | `TopComb.KneserRamsey.SetPairs.card_le_choose` | proved | If the a-sets A(i) and the b-sets B(i) are disjoint for equal indices and meet for different indices, then the number of pairs is at most the binomial coefficient a + b over a. |
| Theorem 18 (Bollobás), equality | `TopComb.KneserRamsey.SetPairs.equality` | proved | In the case of equality the sets A(i) are all a-subsets of a set S with a + b points, and B(i) is the complement of A(i) in S. |
| Proposition 19 | `TopComb.KneserRamsey.exists_no_inducedMono` | proved | For r ≥ 2 there is one red/blue edge coloring of KG(n, r) such that for no set of at least 2r points the induced Kneser graph on its r-subsets is monochromatic. |
| Corollary 20 | `TopComb.KneserRamsey.exists_no_monochromatic_copy` | proved | For r ≥ 2 there is one red/blue edge coloring of KG(n, r) such that no induced subgraph isomorphic to KG(s, r) with s ≥ 2r is monochromatic. |
| Theorem 21 | `TopComb.KneserRamsey.multiKneserRamsey_le_neighbors` | proved | For any finite number of colors with clique sizes at least 3 the Kneser Ramsey number is at most (m + 1)r plus the sum of the other numbers m(i) − 1. Here m(i) is the Ramsey number with the i-th clique size reduced by one, and m is the largest of these numbers. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.KneserRamsey.exists_forces` | [Lean file](../../lib/TopComb/KneserRamsey/Basic.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.exists_completeForces` | [Lean file](../../lib/TopComb/KneserRamsey/Basic.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.kneserRamsey_one` | [Lean file](../../lib/TopComb/KneserRamsey/Bounds.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.kneserRamsey_comm` | [Lean file](../../lib/TopComb/KneserRamsey/Bounds.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.kneserRamsey_le_mul` | [Lean file](../../lib/TopComb/KneserRamsey/Basic.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.mul_max_le_kneserRamsey` | [Lean file](../../lib/TopComb/KneserRamsey/Bounds.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.exists_monochromatic_triangle_empty_inter` | [Lean file](../../lib/TopComb/KneserRamsey/Triangle.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.exists_triangle_of_density` | [Lean file](../../lib/TopComb/KneserRamsey/Density.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.exists_forces_of_density` | [Lean file](../../lib/TopComb/KneserRamsey/Density.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.kneserRamsey_le_neighbors` | [Lean file](../../lib/TopComb/KneserRamsey/Neighborhood.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.kneserRamsey_diag_le` | [Lean file](../../lib/TopComb/KneserRamsey/Neighborhood.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.kneserRamsey_pred_le` | [Lean file](../../lib/TopComb/KneserRamsey/BlueEdge.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.kneserRamsey_three_le` | [Lean file](../../lib/TopComb/KneserRamsey/BlueEdge.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.ramsey_add_le_kneserRamsey` | [Lean file](../../lib/TopComb/KneserRamsey/Bounds.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.triangle_lower` | [Lean file](../../lib/TopComb/KneserRamsey/TriangleLower.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.hyperRamsey_le_of_palvolgyiForces` | [Lean file](../../lib/TopComb/KneserRamsey/Induced.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.exists_coloring_of_hyperRamsey_pred` | [Lean file](../../lib/TopComb/KneserRamsey/Induced.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.exists_hyperForces` | [Lean file](../../lib/TopComb/KneserRamsey/Induced.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.exists_disjoint_of_color` | [Lean file](../../lib/TopComb/Kneser/UnequalMultiplicities.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.image_kneserGraph_two_mul` | [Lean file](../../lib/TopComb/KneserRamsey/Copies.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.SetPairs.card_le_choose` | [Lean file](../../lib/TopComb/KneserRamsey/SetPairs.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.SetPairs.equality` | [Lean file](../../lib/TopComb/KneserRamsey/SetPairs.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.exists_no_inducedMono` | [Lean file](../../lib/TopComb/KneserRamsey/Interlacing.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.exists_no_monochromatic_copy` | [Lean file](../../lib/TopComb/KneserRamsey/Copies.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |
| `TopComb.KneserRamsey.multiKneserRamsey_le_neighbors` | [Lean file](../../lib/TopComb/KneserRamsey/Neighborhood.lean) | [Audit](../../lib/Audit/KneserRamsey.lean) |

## Differences from the paper

The results are new in the paper except for Theorems 15 and 18, which it cites. The formal proofs of
the new results follow the paper.

Theorems 6 and 16 give arbitrarily large integers n. The paper asks for one sufficiently large n.

Theorem 11 holds for r = 1 as well. The formal proof puts the first two classes of the partition in
the paper together: the sets that meet two fixed points form one class and all other sets the second
class.

The first form of Theorem 14 is stated for every number N with the property in Problem 13. It does
not say that such an N exists.

In Section 1 the lower bound r max(s, t) is stated for s, t ≥ 2, as in Proposition 10. For s = 1 the
Kneser Ramsey number is r.

Theorem 18 is proved by counting permutations. The paper refers to Bollobás. In the formal statement
the points are linearly ordered, and any finite set of points can be ordered.

An edge coloring is a symmetric function on all pairs of finite sets, and only its values on
disjoint r-sets matter.


## Not formalized

- Theorem 12: for r = 2 the Kneser Ramsey number for triangles in both colors is 9, for r = 3 it is
  at most 13, and for r = 2 and the clique sizes 4 and 3 it is between 12 and 14. The paper proves
  this with a search by a SAT solver.
- The explicit colorings of KG(8, 2) and KG(11, 2) in Appendix A, and the reduction to
  satisfiability and the program in Section 3.3 and Appendix B.
- The numbers in Tables 1 and 2 for r = 2 and r = 3. They combine the general bounds with known
  values and bounds of small Ramsey numbers and with Theorem 12.
- The remark after Theorem 6 that the statement fails for α = 1/4 and n = 8, and the example N ≥ 102
  for r = 2 after Theorem 14, which uses a known bound for R(6, 6).
- The introductory remark that 3k points suffice in Problem 4, which concerns triangles without a
  common point.

## Sources consulted

- arXiv:2510.25734v2 (full text)
