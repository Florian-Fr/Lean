# Eliminating Higher-Multiplicity Intersections, II. The Deleted Product Criterion in the r-Metastable Range

Isaac Mabillard, Uli Wagner, *Eliminating Higher-Multiplicity Intersections, II. The Deleted Product
Criterion in the r-Metastable Range*, 32nd International Symposium on Computational Geometry (SoCG
2016), LIPIcs 51, 51:1–51:12; arXiv version dated 2018.

Source: arXiv:1601.00876 — https://arxiv.org/abs/1601.00876

Formalized in this collection; the authors of the paper were not involved.

Almost r-embeddings of finite complexes are characterized by a deleted-product equivariant map in
the r-metastable dimension range. The main sufficiency theorem; the converse follows from the
deleted-product map construction.

Formalization: IntersectionPatterns (papers/1607.01003); AdmissiblePrescribable (papers/2612.02152);
TopComb..

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `IntersectionPatterns.theorem_4_14` | proved | For 2 ≤ r, 1 ≤ d, dimension at most m and (r+1)m+3 ≤ rd, assumes an S_r-map into SW r d, and concludes existence of a continuous map with no common image on any r disjoint faces. This contains the printed case m,d,r ≥ 2 and dim K=m. |
| Theorem 2 | `AdmissiblePrescribable.Final.theorem_4_3` | proved | The iff uses a prescribed dimension bound dd i for each coordinate. Take each dd i = m, then PiK equals the deleted product when dim K ≤ m. |
| Lemma 1 | `AdmissiblePrescribable.Final.theorem_4_3_onlyIf` | proved | The dimension-prescribed no-coincidence condition implies an equivariant map, with no metastable hypothesis; specialize to the uniform dimension bound. |
| Theorem 2 (prescribed dimensions) | `AdmissiblePrescribable.Final.mwInput` | proved | TopComb.MWInput r d for all r, d: for r ≥ 2, d ≥ 2 and dimensions dᵢ with 2 ≤ dᵢ and (r+1)dᵢ + 3 ≤ rd, an 𝔖_r-map from the cells σ₁ × ⋯ × σ_r with dim σᵢ ≤ dᵢ to SW r d gives a map continuous on \|K\| without r-fold coincidence on such cells. With all dᵢ = m this is Theorem 2 for m ≥ 2, since these cells make up the deleted product. |
| Theorem 2 (case of positive-dimensional r-fold intersections) | `TopComb.mwPosInput` | proved-weaker | TopComb.MWPosInput r d: the prescribed-dimension criterion in the case ∑ dᵢ > (r−1)d, in which the r-fold intersections of a map in general position have positive dimension; the form of Skopenkov's Theorem 4.1 (arXiv:1704.00143). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `IntersectionPatterns.theorem_4_14` | [Lean file](../../papers/1607.01003/IntersectionPatterns/Obstructions.lean) | [Audit](../../papers/1607.01003/Audit.lean) |
| `AdmissiblePrescribable.Final.theorem_4_3` | [Lean file](../../papers/2612.02152/AdmissiblePrescribable/MWPos/LMLFinal.lean) | [Audit](../../papers/2612.02152/Audit.lean) |
| `AdmissiblePrescribable.Final.theorem_4_3_onlyIf` | [Lean file](../../papers/2612.02152/AdmissiblePrescribable/Results/Final.lean) | [Audit](../../papers/2612.02152/Audit.lean) |
| `AdmissiblePrescribable.Final.mwInput` | [Lean file](../../papers/2612.02152/AdmissiblePrescribable/MWPos/LMLFinal.lean) | [Audit](../../papers/2612.02152/Audit.lean) |
| `TopComb.mwPosInput` | [Lean file](../../lib/TopComb/MW/Main/LMLFinal.lean) | [Audit](../../lib/Audit/LML.lean) |

## Differences from the paper

Uses finite abstract complexes as subcomplexes of a standard simplex, functions continuous on the
realization, the zero-row-sum unit matrix sphere SW r d, and a dimension upper bound rather than
equality.

The main endpoint handles m=0,1 as well, with the stated positive-dimensional target.

Theorem 2: IntersectionPatterns.theorem_4_14 has the hypotheses r ≥ 2, d ≥ 1 and (r+1)m + 3 ≤ rd,
without m, d ≥ 2; for m ≤ 1 a map in general position is used. The proof in this collection follows
the library's own route through the prescribed-dimension statements, not the proof of the paper.

Lemma 1: AdmissiblePrescribable.Final.theorem_4_3_onlyIf is stated for prescribed dimensions and
without hypotheses on r and d; the equivariant map is continuous on the deleted product, maps it
into SW r d and commutes with the permutations.


## Not formalized

- Theorem 4 (the algorithm of Filakovský and Vokřínek, quoted) and Corollary 5 (decidability of
  almost r-embeddability in the r-metastable range) are not formalized.
- The local disjunction lemma (Lemma 10), the inductive step (Lemma 12) and the other numbered
  lemmas of the proof have not been individually matched.

## Sources consulted

- https://arxiv.org/pdf/1601.00876 (Lemma 1, Theorem 2, Remarks 3 and algorithmic consequence)
- https://doi.org/10.4230/LIPIcs.SoCG.2016.51
- https://arxiv.org/pdf/1601.00876v2 (one counter for all statements: Lemma 1, Theorem 2, Theorem 4,
  Corollary 5, Lemmas 10 and 12)
