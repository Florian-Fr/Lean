# On Point Coverings of Boxes in ℝ^d

Arseny Akopyan, *On Point Coverings of Boxes in ℝ^d*, Mathematical Notes 83(1), 153–156 (2008).

Source: arXiv:0706.3405 — https://arxiv.org/abs/0706.3405

Formalized in this collection; the authors of the paper were not involved.

Let f(n, d) be the largest number of points that are needed to meet all members of a family of
axis-parallel boxes in ℝ^d without n + 1 pairwise disjoint members. The paper shows f(n, d) < (log_c
2 + o(1)) n (log₂ n)^(d - 1) with c = 9^(1/3) for every fixed d ≥ 2, where log_c 2 is about 0.946.
Propositions 1 to 4, Lemmas 1 and 2, the bound f(n, 2) < n log_c n for n ≥ 5 from the introduction
and Remark 2, and the values f(1, d) = 1 and f(n, 1) = n.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Proposition 4 | `TopComb.Piercing.exists_tendsto_zero_maxBoxPiercingNumber_lt` | proved | For every d ≥ 2 there is a sequence u(n) with limit 0 such that f(n, d) < (log_c 2 + u(n)) n (log₂ n)^(d - 1) for all n ≥ 2. |
| Proposition 4, explicit form | `TopComb.Piercing.maxBoxPiercingNumber_le_mul_logb_pow` | proved | For n, d ≥ 2 one has f(n, d) ≤ (log_c 2 + (d - 1)/log₂ n) n (log₂ n)^(d - 1). |
| Introduction and Remark 2 | `TopComb.Piercing.maxBoxPiercingNumber_two_lt_mul_logb` | proved | For n ≥ 5 one has f(n, 2) < n log_c n. |
| Proposition 3 | `TopComb.Piercing.maxBoxPiercingNumber_two_le_mul_logb_add` | proved | For all n one has f(n, 2) ≤ n log_c n + n. |
| Proposition 2 | `TopComb.Piercing.maxBoxPiercingNumber_two_le_add` | proved | For all k, l, m ≥ 0 and n = k + l + m + 2 one has f(n, 2) ≤ f(k, 2) + f(l, 2) + f(m, 2) + ⌊3n/2⌋. |
| Lemma 2 | `TopComb.Piercing.piercingNumber_le_of_two_lines` | proved | If every member of a finite family of boxes in the plane meets one of two lines that are parallel to the same axis, then ⌊3ν/2⌋ points meet all members, where ν is the largest number of pairwise disjoint members. |
| Lemma 1 | `TopComb.Piercing.maxBoxPiercingNumber_succ_le_add_logb_mul` | proved | One has f(n, d) ≤ n + log₂ n · f(n, d - 1) for all n and all d ≥ 1. |
| Proposition 1 (Fon-Der-Flaass and Kostochka) | `TopComb.Piercing.maxBoxPiercingNumber_succ_le` | proved | For all k, l ≥ 0, n = k + l + 1 and d ≥ 1 one has f(n, d) ≤ f(k, d) + f(l, d) + f(n, d - 1). |
| Introduction, f(1, d) | `TopComb.Piercing.maxBoxPiercingNumber_one_left` | proved | Finitely many pairwise intersecting boxes have a common point, that is, f(1, d) = 1 for all d. |
| Introduction, f(n, 1) | `TopComb.Piercing.maxBoxPiercingNumber_one` | proved | For families of intervals the two numbers agree, that is, f(n, 1) = n for all n. |
| Definition of f(n, d) | `TopComb.Piercing.exists_matchingNumber_eq_and_piercingNumber_eq` | proved | For d ≥ 1 the number f(n, d) is attained by a family with exactly n pairwise disjoint members. |
| Definition of f(n, d), finiteness | `TopComb.Piercing.bddAbove_piercingNumber` | proved | The number f(n, d) is finite for all n and d. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Piercing.exists_tendsto_zero_maxBoxPiercingNumber_lt` | [Lean file](../../lib/TopComb/Piercing/BoxTransversalBounds.lean) | [Audit](../../lib/Audit/BoxTransversals.lean) |
| `TopComb.Piercing.maxBoxPiercingNumber_le_mul_logb_pow` | [Lean file](../../lib/TopComb/Piercing/BoxTransversalBounds.lean) | [Audit](../../lib/Audit/BoxTransversals.lean) |
| `TopComb.Piercing.maxBoxPiercingNumber_two_lt_mul_logb` | [Lean file](../../lib/TopComb/Piercing/BoxTransversalBounds.lean) | [Audit](../../lib/Audit/BoxTransversals.lean) |
| `TopComb.Piercing.maxBoxPiercingNumber_two_le_mul_logb_add` | [Lean file](../../lib/TopComb/Piercing/BoxTransversalBounds.lean) | [Audit](../../lib/Audit/BoxTransversals.lean) |
| `TopComb.Piercing.maxBoxPiercingNumber_two_le_add` | [Lean file](../../lib/TopComb/Piercing/BoxTransversalBounds.lean) | [Audit](../../lib/Audit/BoxTransversals.lean) |
| `TopComb.Piercing.piercingNumber_le_of_two_lines` | [Lean file](../../lib/TopComb/Piercing/BoxTransversalBounds.lean) | [Audit](../../lib/Audit/BoxTransversals.lean) |
| `TopComb.Piercing.maxBoxPiercingNumber_succ_le_add_logb_mul` | [Lean file](../../lib/TopComb/Piercing/BoxTransversalBounds.lean) | [Audit](../../lib/Audit/BoxTransversals.lean) |
| `TopComb.Piercing.maxBoxPiercingNumber_succ_le` | [Lean file](../../lib/TopComb/Piercing/BoxTransversals.lean) | [Audit](../../lib/Audit/BoxTransversals.lean) |
| `TopComb.Piercing.maxBoxPiercingNumber_one_left` | [Lean file](../../lib/TopComb/Piercing/BoxTransversals.lean) | [Audit](../../lib/Audit/BoxTransversals.lean) |
| `TopComb.Piercing.maxBoxPiercingNumber_one` | [Lean file](../../lib/TopComb/Piercing/BoxTransversals.lean) | [Audit](../../lib/Audit/BoxTransversals.lean) |
| `TopComb.Piercing.exists_matchingNumber_eq_and_piercingNumber_eq` | [Lean file](../../lib/TopComb/Piercing/BoxTransversals.lean) | [Audit](../../lib/Audit/BoxTransversals.lean) |
| `TopComb.Piercing.bddAbove_piercingNumber` | [Lean file](../../lib/TopComb/Piercing/BoxTransversals.lean) | [Audit](../../lib/Audit/BoxTransversals.lean) |

## Differences from the paper

The families are finite, and boxes may be repeated. The boxes are products of closed intervals; an
interval may be a single point.

The number f(n, d) is defined with at most n pairwise disjoint members in place of exactly n. For d
≥ 1 both definitions give the same number, which is proved.

The minima in Propositions 1 and 2 are stated as inequalities for all choices of the parts.

Proposition 4 is stated for n ≥ 2. For n = 1 the right-hand side is 0.

Proposition 1, which the paper cites, is proved here with a cut by a hyperplane, as in the proof of
Lemma 2.

Lemma 1 includes d = 1, and Lemma 2 is proved for lines parallel to either axis. In Proposition 4
the term o(1) can be replaced by (d - 1)/log₂ n, and by d/log₂ n for the strict inequality.


## Not formalized

- Remark 1, by which the bound of Lemma 2 is best possible. The paper gives an example with five
  boxes in a figure.
- The lower bounds and the earlier upper bounds of other authors that the introduction quotes, among
  them f(2, 2) = 3.

## Sources consulted

- arXiv:0706.3405v4 (full text)
