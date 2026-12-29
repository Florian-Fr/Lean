# A Note on the Size-Sensitive Packing Lemma

Nabil H. Mustafa, *A Note on the Size-Sensitive Packing Lemma*, arXiv (2015).

Source: arXiv:1509.04020 — https://arxiv.org/abs/1509.04020

Formalized in this collection; the authors of the paper were not involved.

Let a family of subsets of a set with n elements have VC dimension at most d, and let any two
different members differ in at least δ elements. The packing lemma bounds the number of members by a
constant times (n/δ)^d. The size-sensitive form gives a better bound if the members are small and
have few small traces. Theorems 1 and 2 and Lemma 1, with explicit constants, and the bound for the
number of edges of the unit distance graph that the proof of Lemma 1 uses.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 (Haussler) | `TopComb.VCDimension.card_le_mul_div_pow` | proved | A family of subsets of a set with n elements that has VC dimension at most d, and any two different members of which differ in at least δ elements, 1 ≤ δ ≤ n, has at most 2 (4e)^d (n/δ)^d members. |
| Theorem 2 | `TopComb.VCDimension.card_le_of_card_small_traces_le` | proved | Let the members of such a family have at most k elements, and let at most C₀ \|Y\|^d₁ r^(d - d₁) of the traces on Y have at most r elements, for every nonempty set Y and every r ≥ 1. If the family has at least two members, then it has at most 6 C₀ (4d)^d₁ (12d)^(d - d₁) n^d₁ k^(d - d₁) / δ^d members. |
| Lemma 1 (Haussler and Chazelle) | `TopComb.VCDimension.card_le_two_mul_expect_card_trace` | proved | If 4dn/δ - 1 ≤ m ≤ n, then the number of members is at most twice the average number of traces on a set of m points. |
| Proof of Lemma 1, step (i) | `TopComb.VCDimension.sum_card_erase_mem_le` | proved | In a finite family 𝒜 of VC dimension at most d there are at most d \|𝒜\| pairs of members that differ in exactly one element. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.VCDimension.card_le_mul_div_pow` | [Lean file](../../lib/TopComb/VCDimension/PackingLemma.lean) | [Audit](../../lib/Audit/PackingLemma.lean) |
| `TopComb.VCDimension.card_le_of_card_small_traces_le` | [Lean file](../../lib/TopComb/VCDimension/PackingLemma.lean) | [Audit](../../lib/Audit/PackingLemma.lean) |
| `TopComb.VCDimension.card_le_two_mul_expect_card_trace` | [Lean file](../../lib/TopComb/VCDimension/PackingLemma.lean) | [Audit](../../lib/Audit/PackingLemma.lean) |
| `TopComb.VCDimension.sum_card_erase_mem_le` | [Lean file](../../lib/TopComb/VCDimension/UnitDistanceGraph.lean) | [Audit](../../lib/Audit/PackingLemma.lean) |

## Differences from the paper

The condition that two members differ in at least δ elements is stated for different members.

Theorem 2 is stated for families with at least two members. For a single set the printed expression
can be smaller than 1: take one set with one element, k = 1, d₁ < d, δ = n and n large. Two members
give δ ≤ 2k and δ ≤ n, which the proof uses.

In Theorem 2 the condition on the traces is assumed only for nonempty sets Y and integers r ≥ 1. For
empty Y the bound for the number of traces is 0 if d₁ ≥ 1, and for r = 0 it is 0 if d₁ < d, but
there can be an empty trace.

Theorem 2 has the condition d₁ ≤ d. The numbers d, d₁ and k may be 0.

In Lemma 1 the size of the sample is any integer m with 4dn/δ - 1 ≤ m ≤ n, since 4dn/δ - 1 need not
be an integer, and δ ≥ 1 is assumed.

The bounds with O(·) have explicit constants. The constant in Theorem 2 depends only on d, d₁ and
C₀.

The two inequalities in the proof of Lemma 1, which the paper cites from a textbook of Matoušek, are
proved here with other constants.


## Not formalized

- The last section of the paper discusses earlier proofs and contains no numbered statement.

## Sources consulted

- arXiv:1509.04020v2 (full text)
