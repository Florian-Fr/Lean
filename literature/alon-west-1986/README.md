# The Borsuk-Ulam theorem and bisection of necklaces

N. Alon, D. B. West, *The Borsuk-Ulam theorem and bisection of necklaces*, Proceedings of the
American Mathematical Society 98(4), 623–628 (1986).

Source: doi:10.1090/S0002-9939-1986-0861764-9 — https://doi.org/10.1090/S0002-9939-1986-0861764-9

Formalized in this collection; the authors of the paper were not involved.

A Borsuk–Ulam proof of necklace bisection and extensions to continuous splittings, other shares, and
higher dimensions. Bisection of necklaces, Propositions 2.1, 3.3 and 4.3, Theorem 4.1, Conjecture
4.2 (Alon’s theorem), and Theorems 5.1 and 5.2 on checkerboards in the cube.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Introduction (discrete bisection) | `TopComb.Necklace.exists_isSplitting` | proved | Specialize k=2; the upper bound is q actual cuts. |
| Proposition 2.1; Theorem 4.1 (upper bound) | `TopComb.Necklace.splits` | proved | Continuous increment splitting for all positive numbers r of recipients generalizes the bisection and power-of-two upper bound. Repeated cuts can be removed; the number of actual cuts is at most (r−1)q. |
| Proposition 3.3 (Hobby–Rice, cited) | `TopComb.hobby_rice_sign` | proved | Measurable sign function with at most q changes annihilates q integrable real-valued functions; equivalent to the signed interval integral form up to endpoint values. |
| Section 2, odd numbers of beads | `TopComb.Necklace.exists_necklace_bisection_advantage` | proved | For each type with an odd number of beads the thief with the additional bead can be chosen. |
| Section 4, c(m, k) ≥ (m − 1) k | `TopComb.Necklace.exists_measures_forall_cuts_le` | proved | The lower bound for colors on consecutive intervals; together with splits it gives c(m, k) = (m − 1) k for all m, which is Theorem 4.1 and Conjecture 4.2. |
| Proposition 4.3 | `TopComb.Necklace.exists_two_cuts` | proved | For a measurable set A ⊆ (0, 1], its complement, and 0 ≤ α ≤ 1, an arc of length α of the circle contains the fraction α of both. |
| Theorem 5.1 (existence) | `TopComb.Necklace.exists_checkerboard_bisection` | proved | For odd d and k finite measures on ℝ^d for which the hyperplanes orthogonal to the axes are null sets there is a bisection with k cuts, repeated cuts allowed. |
| Theorem 5.1 (best possible) | `TopComb.Necklace.exists_coloring_forall_le_cuts` | proved | For d ≥ 1 and k ≥ 1 there is a k-coloring of the cube for which every bisection has at least k cuts. |
| Theorem 5.2 | `TopComb.Necklace.exists_set_forall_ne` | proved | For even d ≥ 2 and every n there is a measurable subset A of the cube such that no bisection with at most n cuts halves A. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Necklace.exists_isSplitting` | [Lean file](../../lib/TopComb/Necklace/BeadRounding.lean) | [Audit](../../lib/Audit/MatousekChapters1to4.lean) |
| `TopComb.Necklace.splits` | [Lean file](../../lib/TopComb/Necklace/Alon.lean) | [Audit](../../lib/Audit/Necklace.lean) |
| `TopComb.hobby_rice_sign` | [Lean file](../../lib/TopComb/HobbyRice/Theorem.lean) | [Audit](../../lib/Audit/HobbyRice.lean) |
| `TopComb.Necklace.exists_necklace_bisection_advantage` | [Lean file](../../lib/TopComb/Necklace/Quotas.lean) | [Audit](../../lib/Audit/NecklaceQuotas.lean) |
| `TopComb.Necklace.exists_measures_forall_cuts_le` | [Lean file](../../lib/TopComb/Necklace/MinimalCuts.lean) | [Audit](../../lib/Audit/MinimalCuts.lean) |
| `TopComb.Necklace.exists_two_cuts` | [Lean file](../../lib/TopComb/Necklace/ProportionalCuts.lean) | [Audit](../../lib/Audit/NecklaceBisections.lean) |
| `TopComb.Necklace.exists_checkerboard_bisection` | [Lean file](../../lib/TopComb/Necklace/Checkerboard.lean) | [Audit](../../lib/Audit/NecklaceBisections.lean) |
| `TopComb.Necklace.exists_coloring_forall_le_cuts` | [Lean file](../../lib/TopComb/Necklace/Checkerboard.lean) | [Audit](../../lib/Audit/NecklaceBisections.lean) |
| `TopComb.Necklace.exists_set_forall_ne` | [Lean file](../../lib/TopComb/Necklace/Checkerboard.lean) | [Audit](../../lib/Audit/NecklaceBisections.lean) |

## Differences from the paper

The cuts form a monotone sequence, so repeated cuts are allowed. In the existence statement pairs of
equal cuts can be removed, and so can cuts at the ends of [0, 1] because d is odd. The lower bounds
hold in particular for sequences without repetitions.

Theorem 5.1 is stated for arbitrary finite measures with null hyperplanes; for a coloring take the
volumes restricted to the colors.

Boxes are half-open, so that they partition the half-open unit cube.

For Theorem 5.2 the set A is a chain of small cubes along the diagonal; the paper uses a strip
around the diagonal and gives the details for d = 2.


## Not formalized

- Lemma 4.4 (Liapounoff), a cited result, and its consequence that a measurable set contains the
  fraction α of each color.

## Sources consulted

- Author copy on https://web.math.princeton.edu/~nalon/ (pp. 623–628, complete)
- https://www.tau.ac.il/~nogaa/PDFS/Publications/The%20Borsuk-Ulam%20Theorem%20and%20bisection%20of%20necklaces.pdf
  (pp. 623–628)
- https://collaborate.princeton.edu/en/publications/the-borsuk-ulam-theorem-and-bisection-of-necklaces/
