# Splitting necklaces

N. Alon, *Splitting necklaces*, Advances in Mathematics 63(3), 247–253 (1987).

Source: doi:10.1016/0001-8708(87)90055-7 — https://doi.org/10.1016/0001-8708(87)90055-7

Formalized in this collection; the authors of the paper were not involved.

Discrete and continuous fair splitting of a multicolored necklace among any positive number of
recipients. Theorems 1.1, 1.2 and 2.1 with the statements that the number of cuts is best possible.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.Necklace.exists_isSplitting` | proved | For a sequence of N beads of q colors, every color count divisible by k, the result gives a division into k shares with at most (k−1)q cuts because repetitions of cut positions are allowed. |
| Theorems 1.2 and 2.1 (existence) | `TopComb.Necklace.splits` | proved | For r≥1 it splits the increments of an arbitrary finite family of continuous functions on [0,1] into r equal shares with (r−1)m cuts. Take their cumulative distribution functions for the Lebesgue-measurable color sets. The interval coloring form is a consequence. Theorem 1.2 treats continuous probability measures; apply the cumulative-function statement to their continuous CDFs. Theorem 2.1 takes CDFs of color-restricted Lebesgue measure. |
| Theorem 1.2 | `TopComb.Necklace.necklace_unitInterval` | proved | d probability measures on [0, 1] without atoms (IsProbabilityMeasure, NullSingletonClass) and q ≥ 1 thieves: there are cuts 0 = t₀ ≤ ⋯ ≤ t_{(q−1)d+1} = 1, repetitions allowed, and an assignment of the closed pieces [t_j, t_{j+1}] to the thieves giving each thief 1/q of every measure. This is the printed statement, with continuity of the measures read as absence of atoms. |
| Theorem 1.2 (measures on ℝ) | `TopComb.Necklace.necklace_measures` | proved | The same conclusion for atomless probability measures on ℝ with μ([0, 1]) = 1, the cut sequence being a real IsCutSeq from 0 to 1; derived from TopComb.Necklace.splits through the cumulative distribution functions. |
| Theorem 1.2 (as Theorem 6.6.1 of Matoušek, Using the Borsuk–Ulam theorem) | `UsingBorsukUlam.theorem_6_6_1` | proved | The book package's statement, identical to TopComb.Necklace.necklace_unitInterval and proved by it. |
| Theorem 1.1 (best possible) | `TopComb.Necklace.exists_necklace_forall_isSplitting_le` | proved | For a ≥ 1 there is a necklace with k a beads of each of q types, the types in consecutive order, for which every k-splitting has at least (k − 1) q cuts. |
| Theorems 1.2 and 2.1 (best possible) | `TopComb.Necklace.exists_measures_forall_cuts_le` | proved | For the uniform distributions on d consecutive intervals, which form an interval coloring, every division that gives each of q thieves 1/q of each measure has at least (q − 1) d cuts. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Necklace.exists_isSplitting` | [Lean file](../../lib/TopComb/Necklace/BeadRounding.lean) | [Audit](../../lib/Audit/MatousekChapters1to4.lean) |
| `TopComb.Necklace.splits` | [Lean file](../../lib/TopComb/Necklace/Alon.lean) | [Audit](../../lib/Audit/Necklace.lean) |
| `TopComb.Necklace.necklace_unitInterval` | [Lean file](../../lib/TopComb/Necklace/Measures.lean) | [Audit](../../lib/Audit/MatousekChapters1to4.lean) |
| `TopComb.Necklace.necklace_measures` | [Lean file](../../lib/TopComb/Necklace/Measures.lean) | [Audit](../../lib/Audit/MatousekChapters1to4.lean) |
| `UsingBorsukUlam.theorem_6_6_1` | [Lean file](../../books/using-borsuk-ulam/UsingBorsukUlam/Chapter6.lean) | [Audit](../../books/using-borsuk-ulam/AuditChapter6.lean) |
| `TopComb.Necklace.exists_necklace_forall_isSplitting_le` | [Lean file](../../lib/TopComb/Necklace/MinimalCuts.lean) | [Audit](../../lib/Audit/MinimalCuts.lean) |
| `TopComb.Necklace.exists_measures_forall_cuts_le` | [Lean file](../../lib/TopComb/Necklace/MinimalCuts.lean) | [Audit](../../lib/Audit/MinimalCuts.lean) |

## Differences from the paper

Repeated cuts represent a bound on the number of actual cuts; the continuous statement is in terms
of continuous cumulative functions, not interval colorings directly.

In the discrete statement the necklace is a word b : Fin N → Fin q, and a splitting is a sequence of
cut positions 0 = c₀ ≤ c₁ ≤ ⋯ ≤ c_{(k−1)q+1} = N between the beads with an assignment of the (k−1)q
+ 1 pieces to the k thieves, each thief receiving the same number of beads of each type.

In the measure form the pieces are the closed intervals [t_j, t_{j+1}], which overlap only in cut
points, of measure zero for atomless measures.


## Not formalized

- Propositions 3.1 and 3.2, the steps of the proof, are not stated separately in the form of the
  paper; TopComb.Necklace.splits has its own proof by prime powers and gluing.

## Sources consulted

- https://web.math.princeton.edu/~nalon/PDFS/Publications2/Splitting%20necklaces.pdf (Theorems 1.1
  and 2.1)
- https://www.sciencedirect.com/science/article/pii/0001870887900557
- https://arxiv.org/abs/1701.04955 (Theorem 2.1, restatement of the discrete theorem; reference list
  for the venue)
- J. Matoušek, Using the Borsuk–Ulam theorem, Theorem 6.6.1, p. 168 (measure form)
