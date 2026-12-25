# Strengthening relationships between neural ideals and receptive fields

Angelique Morvant, *Strengthening relationships between neural ideals and receptive fields*, arXiv
preprint (2018).

Source: arXiv:1803.03204 — https://arxiv.org/abs/1803.03204

Formalized in this collection; the authors of the paper were not involved.

The converses of the implications from neural ideals to the receptive field relations of Types 4 to
6 do not hold in general; stronger relations give equivalences. All numbered results.

Formalization: TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Proposition 2.5 (Type 1) | `TopComb.NeuralIdeal.prod_mem_neuralIdeal_iff` | proved | x_σ is in the neural ideal iff the fields of σ have no common point. |
| Proposition 2.5 (Type 2) | `TopComb.NeuralIdeal.pseudomonomial_mem_neuralIdeal_iff_subset` | proved | The pseudomonomial is in the neural ideal iff the intersection over σ lies in the union over τ. |
| Proposition 2.5 (Type 3) | `TopComb.NeuralIdeal.prod_one_sub_mem_neuralIdeal_iff` | proved | The product of the 1 − x_i is in the neural ideal iff the fields cover. |
| Proposition 2.6 (Type 4) | `TopComb.NeuralIdeal.fieldRegion_eq_of_add_mem_neuralIdeal` | proved | Equal regions from a sum of two pseudomonomials. |
| Proposition 2.6 (Type 5) | `TopComb.NeuralIdeal.subset_of_sum_mem_neuralIdeal` | proved | Each region lies in the union of the others. |
| Proposition 2.6 (Type 6) | `TopComb.NeuralIdeal.subset_iUnion_of_sum_add_one_mem_neuralIdeal` | proved | The regions cover. |
| Theorem 3.2 (Type 4) | `TopComb.NeuralIdeal.exists_type_four_converse_fails` | proved | For the code of all words on two neurons and σ₁ = τ₁ = {1}, σ₂ = τ₂ = {2} the converse does not hold. |
| Lemma 3.1 (Type 5, even number of terms) | `TopComb.NeuralIdeal.exists_type_five_converse_fails_even` | proved | The code {∅, 12, 13, 14, 123}. |
| Lemma 3.1 (Type 5, odd number of terms) | `TopComb.NeuralIdeal.exists_type_five_converse_fails_odd` | proved | The code {∅, 12, 13, 14, 123, 145}. |
| Lemma 3.1 (Type 6) | `TopComb.NeuralIdeal.exists_type_six_converse_fails` | proved | The code {1, 2, 12}. |
| Theorem 3.3 (Type 5) | `TopComb.NeuralIdeal.sum_mem_neuralIdeal_iff_of_card_le_three` | proved | For at most three terms the implication can be reversed. |
| Theorem 3.3 (Type 4) | `TopComb.NeuralIdeal.add_mem_neuralIdeal_iff_of_unique` | proved | For one neuron the implication can be reversed. |
| Theorem 4.1 (Type 5) | `TopComb.NeuralIdeal.sum_mem_neuralIdeal_iff` | proved | The sum is in the neural ideal iff for every subset σ of odd size the intersection over σ lies in the union of the other fields. |
| Theorem 4.1 (Type 6) | `TopComb.NeuralIdeal.sum_add_one_mem_neuralIdeal_iff` | proved | For pairwise disjoint fields the sum plus one is in the neural ideal iff the fields cover. |
| Theorem 4.1 (Type 4) | `TopComb.NeuralIdeal.add_mem_neuralIdeal_iff` | proved | A sum of two pseudomonomials is in the neural ideal iff the two regions agree. |
| Theorem 4.2 and Corollary 4.3 (Type 5) | `TopComb.NeuralIdeal.sum_mem_vanishingIdeal_iff` | proved | The sum vanishes on the code iff for every subset σ of odd size the intersection over σ lies in the union of the other fields. |
| Theorem 4.2 and Corollary 4.3 (Type 6) | `TopComb.NeuralIdeal.sum_add_one_mem_vanishingIdeal_iff` | proved | For pairwise disjoint fields the sum plus one vanishes on the code iff the fields cover. |
| Corollary 4.4 (Type 4) | `TopComb.NeuralIdeal.add_mem_vanishingIdeal_iff` | proved | For arbitrary index sets the sum of two products vanishes on the code iff the two regions agree. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.NeuralIdeal.prod_mem_neuralIdeal_iff` | [Lean file](../../lib/TopComb/NeuralIdeal/ReceptiveFields.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.pseudomonomial_mem_neuralIdeal_iff_subset` | [Lean file](../../lib/TopComb/NeuralIdeal/ReceptiveFields.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.prod_one_sub_mem_neuralIdeal_iff` | [Lean file](../../lib/TopComb/NeuralIdeal/ReceptiveFields.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.fieldRegion_eq_of_add_mem_neuralIdeal` | [Lean file](../../lib/TopComb/NeuralIdeal/ReceptiveFields.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.subset_of_sum_mem_neuralIdeal` | [Lean file](../../lib/TopComb/NeuralIdeal/ReceptiveFields.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.subset_iUnion_of_sum_add_one_mem_neuralIdeal` | [Lean file](../../lib/TopComb/NeuralIdeal/ReceptiveFields.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.exists_type_four_converse_fails` | [Lean file](../../lib/TopComb/NeuralIdeal/ReceptiveFields.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.exists_type_five_converse_fails_even` | [Lean file](../../lib/TopComb/NeuralIdeal/ReceptiveFields.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.exists_type_five_converse_fails_odd` | [Lean file](../../lib/TopComb/NeuralIdeal/ReceptiveFields.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.exists_type_six_converse_fails` | [Lean file](../../lib/TopComb/NeuralIdeal/ReceptiveFields.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.sum_mem_neuralIdeal_iff_of_card_le_three` | [Lean file](../../lib/TopComb/NeuralIdeal/ReceptiveFields.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.add_mem_neuralIdeal_iff_of_unique` | [Lean file](../../lib/TopComb/NeuralIdeal/ReceptiveFields.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.sum_mem_neuralIdeal_iff` | [Lean file](../../lib/TopComb/NeuralIdeal/ReceptiveFields.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.sum_add_one_mem_neuralIdeal_iff` | [Lean file](../../lib/TopComb/NeuralIdeal/ReceptiveFields.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.add_mem_neuralIdeal_iff` | [Lean file](../../lib/TopComb/NeuralIdeal/ReceptiveFields.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.sum_mem_vanishingIdeal_iff` | [Lean file](../../lib/TopComb/NeuralIdeal/ReceptiveFields.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.sum_add_one_mem_vanishingIdeal_iff` | [Lean file](../../lib/TopComb/NeuralIdeal/ReceptiveFields.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |
| `TopComb.NeuralIdeal.add_mem_vanishingIdeal_iff` | [Lean file](../../lib/TopComb/NeuralIdeal/ReceptiveFields.lean) | [Audit](../../lib/Audit/NeuralIdeal.lean) |

## Differences from the paper

Type 2 is stated for disjoint σ and τ, which the notion of a pseudomonomial implies.

Type 4 needs only σ₁ ∩ τ₁ = ∅ and σ₂ ∩ τ₂ = ∅.

The printed proof of Theorem 3.3 for n = 1 does not list the code {∅}; the statement covers it.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://arxiv.org/abs/1803.03204v1 (TeX: Propositions 2.5 and 2.6, Lemma 3.1, Theorems 3.2 and
  3.3, Theorems 4.1 and 4.2, Corollaries 4.3 and 4.4)
