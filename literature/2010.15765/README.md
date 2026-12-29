# Optimal bounds for the colorful fractional Helly theorem

Denys Bulavka, Afshin Goodarzi, Martin Tancer, *Optimal bounds for the colorful fractional Helly
theorem*, arXiv (2020).

Source: arXiv:2010.15765 — https://arxiv.org/abs/2010.15765

Formalized in this collection; the authors of the paper were not involved.

If at least the share α of the colorful (d + 1)-tuples of d + 1 finite families of convex sets in
dimension d have a common point, then in some family at least the share 1 - (1 - α)^(1/(d+1)) of the
sets have a common point. This bound was conjectured by Kim and is optimal. The proof extends the
exterior algebra approach of Kalai to colored d-collapsible complexes and gives optimal bounds also
for faces with several vertices of every color. Theorems 5, 6, 7, 10 and 12, Conjecture 8 of Kim,
Propositions 9 and 14, Lemma 15 (i) and the optimality of the bounds in Theorems 5 and 12.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 5 | `TopComb.Leray.colorful_fractional_helly_of_convex` | proved | The optimal colorful fractional Helly theorem for finite families of convex sets. |
| Theorem 7 | `TopComb.Leray.IsCollapsible.exists_colorful_card_ge` | proved | The optimal colorful fractional Helly theorem for d-collapsible complexes. |
| Conjecture 8 | `TopComb.Leray.ncard_colorful_tuples_add_prod_le_of_convex` | proved | If no r_i + 1 sets of the i-th family have a common point, then at most ∏ n_i - ∏ (n_i - r_i) of the colorful tuples have a common point. |
| Proposition 9 | `TopComb.Leray.IsCollapsible.ncard_rainbow_faces_add_prod_le` | proved | The bound of Kim for d-collapsible complexes. |
| Theorem 10 | `TopComb.Leray.IsCollapsible.ncard_colorful_faces_le` | proved | The number of the faces with k_i vertices of color i is at most the number of the sets with k_i vertices of color i that have at most d vertices outside a set R with r_i vertices of color i. |
| Theorem 12 | `TopComb.Leray.IsCollapsible.exists_card_ge_of_colorfulThreshold_le` | proved | The fractional Helly theorem for faces with k_i vertices of color i. |
| Remark 13 | `TopComb.Leray.colorfulThreshold_eq_sum` | proved | The threshold in Theorem 12 is the probability that at most d of certain independent events do not occur. |
| Proposition 14 | `TopComb.Leray.IsCollapsible.exists_card_gt_of_colorfulThreshold_lt` | proved | The version of Theorem 12 with strict inequalities. |
| Lemma 15 (i) | `TopComb.sum_setsOfType_mul_le` | proved | For a function that is decreasing with respect to inclusion the average over samples without repetition is at most the average over samples with repetition. |
| Theorem 10 for tuples | `TopComb.Leray.IsCollapsible.card_tuples_le` | proved | The bound for the number of the tuples with prescribed colors whose entries form a face. The entries may be repeated. |
| Section 4, density | `TopComb.Leray.IsCollapsible.ncard_colorful_faces_le_colorfulThreshold` | proved | The share of the faces among the sets with k_i vertices of color i is at most the threshold for the numbers r_i / n_i. |
| Section 4, formula for p_k | `TopComb.Leray.card_colorful_sets_eq_sum` | proved | The number of the sets with k_i vertices of color i and at most d vertices outside R as a sum of products of binomial coefficients. |
| Section 4, tightness of Theorem 12 | `TopComb.Leray.exists_convex_family_of_lt_colorfulThreshold` | proved | Hyperplanes in general position and copies of the space show that the threshold cannot be replaced by a smaller number. |
| Introduction, tightness of Theorem 5 | `TopComb.Leray.exists_convex_family_of_lt` | proved | The bound in the colorful fractional Helly theorem cannot be replaced by a larger one. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Leray.colorful_fractional_helly_of_convex` | [Lean file](../../lib/TopComb/Leray/ColorfulFractionalHelly.lean) | [Audit](../../lib/Audit/ColorfulFractionalHelly.lean) |
| `TopComb.Leray.IsCollapsible.exists_colorful_card_ge` | [Lean file](../../lib/TopComb/Leray/ColorfulFractionalHelly.lean) | [Audit](../../lib/Audit/ColorfulFractionalHelly.lean) |
| `TopComb.Leray.ncard_colorful_tuples_add_prod_le_of_convex` | [Lean file](../../lib/TopComb/Leray/ColorfulFractionalHelly.lean) | [Audit](../../lib/Audit/ColorfulFractionalHelly.lean) |
| `TopComb.Leray.IsCollapsible.ncard_rainbow_faces_add_prod_le` | [Lean file](../../lib/TopComb/Leray/CollapseSaturation.lean) | [Audit](../../lib/Audit/ColorfulFractionalHelly.lean) |
| `TopComb.Leray.IsCollapsible.ncard_colorful_faces_le` | [Lean file](../../lib/TopComb/Leray/ColorfulFaceNumbers.lean) | [Audit](../../lib/Audit/ColorfulFractionalHelly.lean) |
| `TopComb.Leray.IsCollapsible.exists_card_ge_of_colorfulThreshold_le` | [Lean file](../../lib/TopComb/Leray/ColorfulFractionalHelly.lean) | [Audit](../../lib/Audit/ColorfulFractionalHelly.lean) |
| `TopComb.Leray.colorfulThreshold_eq_sum` | [Lean file](../../lib/TopComb/Leray/ColorfulFractionalHelly.lean) | [Audit](../../lib/Audit/ColorfulFractionalHelly.lean) |
| `TopComb.Leray.IsCollapsible.exists_card_gt_of_colorfulThreshold_lt` | [Lean file](../../lib/TopComb/Leray/ColorfulFractionalHelly.lean) | [Audit](../../lib/Audit/ColorfulFractionalHelly.lean) |
| `TopComb.sum_setsOfType_mul_le` | [Lean file](../../lib/TopComb/Combinatorics/SamplingWithRepetition.lean) | [Audit](../../lib/Audit/ColorfulFractionalHelly.lean) |
| `TopComb.Leray.IsCollapsible.card_tuples_le` | [Lean file](../../lib/TopComb/Leray/ColorfulTuples.lean) | [Audit](../../lib/Audit/ColorfulFractionalHelly.lean) |
| `TopComb.Leray.IsCollapsible.ncard_colorful_faces_le_colorfulThreshold` | [Lean file](../../lib/TopComb/Leray/ColorfulFractionalHelly.lean) | [Audit](../../lib/Audit/ColorfulFractionalHelly.lean) |
| `TopComb.Leray.card_colorful_sets_eq_sum` | [Lean file](../../lib/TopComb/Leray/ColorfulFractionalHellySharp.lean) | [Audit](../../lib/Audit/ColorfulFractionalHelly.lean) |
| `TopComb.Leray.exists_convex_family_of_lt_colorfulThreshold` | [Lean file](../../lib/TopComb/Leray/ColorfulFractionalHellySharp.lean) | [Audit](../../lib/Audit/ColorfulFractionalHelly.lean) |
| `TopComb.Leray.exists_convex_family_of_lt` | [Lean file](../../lib/TopComb/Leray/ColorfulFractionalHellySharp.lean) | [Audit](../../lib/Audit/ColorfulFractionalHelly.lean) |

## Differences from the paper

Theorem 6 is the reformulation of Theorem 5 for nerves and is covered by Theorem 5 and Theorem 7.

The complexes with many copies of every vertex and the passage to the limit are replaced by a
version of Theorem 10 for tuples with repetitions. It gives the inequality between the densities for
every complex.

Theorem 12 is stated with the condition k_i ≤ n_i, which belongs to the notation of the paper.

Theorem 10 is stated for all d ≥ 0 and without the condition k ≤ n.


## Not formalized

- Lemma 15 (ii), that the complex with m copies of every vertex is d-collapsible, is not needed and
  not stated.

## Sources consulted

- arXiv:2010.15765v2 (full text)
