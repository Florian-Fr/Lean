# Eliminating Higher-Multiplicity Intersections, I. A Whitney Trick for Tverberg-Type Problems

I. Mabillard, U. Wagner, *Eliminating Higher-Multiplicity Intersections, I. A Whitney Trick for
Tverberg-Type Problems*, arXiv preprint (expanded version of SoCG 2014 paper 'Eliminating Tverberg
Points, I. An Analogue of the Whitney Trick') (2015).

Source: arXiv:1508.02349 — https://arxiv.org/abs/1508.02349

Formalized in this collection; the authors of the paper were not involved.

A deleted-product criterion for the existence of maps without r-fold intersections of disjoint
faces, using a higher-multiplicity Whitney trick. Equivalence of equivariant-map existence to almost
r-embedding existence (Theorem 7, and the critical-range part of SoCG Theorem 3); Theorem 11 through
a stronger later theorem.

Formalization: Paper packages papers/1502.00947 and papers/1510.07984, relying on TopComb PL and MW
program and papers/2612.02152; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 7 (map criterion) | `TverbergCounterexamples.theorem_1` | proved | For r≥2, k≥3, all faces of K have dim≤(r−1)k. Equates existence of continuous S_r-map from the deleted product to S(W_r^{⊕rk}) with a continuous map K→R^{rk} without r-fold intersections of pairwise disjoint faces. |
| Theorem 7 (critical dimension formula) | `TverbergCounterexamples.mw14_deleted_product_criterion` | proved | Parameters (r−1)d=rm, d≥m+3 and face dim≤m; uses audited CodimTwoPL instance (main-branch named guard now present). Equivalence stated for map criterion, via PiK and NoCoincidence. |
| Theorem 7 (alternate citation) | `TverbergViaConstraints.theorem_3_3` | proved | Same critical-range form as TverbergCounterexamples.theorem_1, with dimension at most rather than equal. |
| Theorem 11 (in a stronger later form) | `TverbergCounterexamples.exists_isAlmostEmb_of_not_isPrimePow` | proved | For r ≥ 2 not a prime power and every d ≥ 2r+1, an almost r-embedding Δ_{(r−1)(d+1)} → ℝ^d (continuous on the simplex, no r pairwise disjoint nonempty faces with a common image point). The printed Theorem 11 is the case d = 3r, r ≥ 6 (N = (3r+1)(r−1)); the Lean statement is Theorem 1.1 of arXiv:1511.03501. The CodimTwoPL (2r) instance is supplied by TverbergCounterexamples.codimTwoPL. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TverbergCounterexamples.theorem_1` | [Lean file](../../papers/1502.00947/TverbergCounterexamples/Results.lean) | [Audit](../../papers/1502.00947/Audit.lean) |
| `TverbergCounterexamples.mw14_deleted_product_criterion` | [Lean file](../../papers/1502.00947/TverbergCounterexamples/Counterexample.lean) | [Audit](../../papers/1502.00947/Audit.lean) |
| `TverbergViaConstraints.theorem_3_3` | [Lean file](../../papers/1510.07984/TverbergViaConstraints/Results.lean) | [Audit](../../papers/1510.07984/Audit.lean) |
| `TverbergCounterexamples.exists_isAlmostEmb_of_not_isPrimePow` | [Lean file](../../papers/1502.00947/TverbergCounterexamples/Counterexample.lean) | [Audit](../../papers/1502.00947/Audit.lean) |

## Differences from the paper

Preprint v1 labels the criterion Theorem 7. Conference Theorem 3 has d(r−1)≥r dim K (and codim≥3),
whereas these statements use d=rk or equality in the critical dimension bound; the extra strict
range follows by general position but is not asserted by these names. Neither statement displays the
equivalent vanishing of the cohomological obstruction explicitly. The library accepts dim K at most
the bound instead of exactly.

Theorem 7: the conditions (r−1)d = rm and d − m ≥ 3 force d = rk, m = (r−1)k with k ≥ 3;
TverbergCounterexamples.theorem_1 and TverbergViaConstraints.theorem_3_3 are stated with k,
mw14_deleted_product_criterion with d and m. The deleted product is the set of r-tuples of points of
pairwise disjoint faces of K, and S^{d(r−1)−1} is the unit sphere S(W_r^{⊕d}).

Theorem 11 is covered by a stronger later theorem (Avvakumov, Mabillard, Skopenkov and Wagner):
every d ≥ 2r+1 and every r ≥ 2 that is not a prime power, not only d = 3r and r ≥ 6.


## Not formalized

- The equivalence with the vanishing of the obstruction o(K^r_Δ), the polynomial-time decision
  algorithm (Corollary 9), Lemma 5 (the r-fold van Kampen obstruction), the higher-multiplicity
  Whitney trick (Theorem 17) and the r-fold finger moves (Lemma 43, Corollary 44) are not mapped.
- The prismatic maps of Section 5 (Corollary 14, Proposition 51, Theorem 56) and Question 15 are not
  formalized. Lemma 4 (necessity of the criterion) is formalized only in the range of Theorem 7;
  Theorem 10 (Özaydin) belongs to the record for Özaydin's preprint.

## Sources consulted

- https://arxiv.org/pdf/1508.02349 (v1 Theorem 7 p. 5, Theorem 11 p. 6, Theorem 17 p. 8)
- https://research-explorer.ista.ac.at/download/2159/4735/IST-2016-534-v1%2B1_Eliminating_Tverberg_points_I._An_analogue_of_the_Whitney_trick.pdf
  (conference Theorem 3)
