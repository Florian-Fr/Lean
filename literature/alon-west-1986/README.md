# The Borsuk-Ulam theorem and bisection of necklaces

N. Alon, D. B. West, *The Borsuk-Ulam theorem and bisection of necklaces*, Proceedings of the
American Mathematical Society 98(4), 623–628 (1986).

Source: doi:10.1090/S0002-9939-1986-0861764-9 — https://doi.org/10.1090/S0002-9939-1986-0861764-9

Formalized in this collection; the authors of the paper were not involved.

A Borsuk–Ulam proof of necklace bisection and extensions to continuous splittings, other shares, and
higher dimensions. Discrete bisection, continuous bisection (Proposition 2.1), and upper bound of
the splitting theorem for powers of two (Theorem 4.1).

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

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Necklace.exists_isSplitting` | [Lean file](../../lib/TopComb/Necklace/BeadRounding.lean) | [Audit](../../lib/Audit/MatousekChapters1to4.lean) |
| `TopComb.Necklace.splits` | [Lean file](../../lib/TopComb/Necklace/Alon.lean) | [Audit](../../lib/Audit/Necklace.lean) |
| `TopComb.hobby_rice_sign` | [Lean file](../../lib/TopComb/HobbyRice/Theorem.lean) | [Audit](../../lib/Audit/HobbyRice.lean) |

## Differences from the paper

Theorem 4.1 concerns the optimal worst-case count; Lean maps the upper bound only and allows
arbitrary positive recipient counts. Continuous functions used in the increment splitting encode
cumulative measures.


## Not formalized

- Splitting in other ratios (Section 4), higher-dimensional results in Section 5 (including Theorem
  5.1) and sharpness not mapped.

## Sources consulted

- https://www.tau.ac.il/~nogaa/PDFS/Publications/The%20Borsuk-Ulam%20Theorem%20and%20bisection%20of%20necklaces.pdf
  (pp. 623–628)
- https://collaborate.princeton.edu/en/publications/the-borsuk-ulam-theorem-and-bisection-of-necklaces/
