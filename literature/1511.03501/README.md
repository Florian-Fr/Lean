# Eliminating Higher-Multiplicity Intersections, III. Codimension 2

S. Avvakumov, I. Mabillard, A. Skopenkov, U. Wagner, *Eliminating Higher-Multiplicity Intersections,
III. Codimension 2*, Israel Journal of Mathematics 245 (2021), 501–534, DOI
10.1007/s11856-021-2216-z.

Source: arXiv:1511.03501 — https://arxiv.org/abs/1511.03501

Formalized in this collection; the authors of the paper were not involved.

Codimension-two intersection elimination gives counterexamples to topological Tverberg already in
dimension 2r+1 for non-prime-power multiplicity. Theorems 1.1 (with its consequence for the
topological Tverberg conjecture), 1.3(a), and 1.5 (the zero algebraic intersection criterion),
within the compared encoding.

Formalization: TverbergCounterexamples (papers/1502.00947); TopComb and AdmissiblePrescribable..

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TverbergCounterexamples.exists_isAlmostEmb_of_not_isPrimePow` | proved | The simplex has (r−1)(d+1)+1 vertices; d ≥ 2r+1 and non-prime-power r ≥ 2. IsAlmostEmb is continuity plus no r-fold intersection of pairwise disjoint nonempty faces. A CodimTwoPL instance is supplied by the library. |
| Theorem 1.1 (consequence in §1.1: the topological Tverberg conjecture does not hold) | `TverbergCounterexamples.not_topTverbergConjecture_of_codimTwoPL` | proved | ¬ TopComb.TopTverbergConjecture (the conjecture for all r ≥ 2 and d ≥ 1), from the almost 6-embedding Δ₇₀ → ℝ¹³ of the first sentence of Theorem 1.1; the CodimTwoPL 12 instance is supplied by TverbergCounterexamples.codimTwoPL. |
| Theorem 1.3(a) | `TverbergCounterexamples.amsw_almost_embedding` | proved | For k≥2, non-prime-power r≥2, gives continuous map to ℝ^(kr) with no disjoint-face coincidence when each face has dimension ≤k(r−1), hence on a complex of that dimension. CodimTwoPL is discharged by codimTwoPL. |
| Theorem 1.5 | `TverbergCounterexamples.amsw_almost_embedding_of_integer` | proved | Uses k≥2, k+r≥5, dimension upper bound k(r−1), a map with IsGP and IsStrongGP, and interNum=0 on each top deleted-product cell. Returns a general-position, strongly general-position map with NoCoincidence. Need to compare strong GP to the printed general-position definition explicitly. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TverbergCounterexamples.exists_isAlmostEmb_of_not_isPrimePow` | [Lean file](../../papers/1502.00947/TverbergCounterexamples/Counterexample.lean) | [Audit](../../papers/1502.00947/Audit.lean) |
| `TverbergCounterexamples.not_topTverbergConjecture_of_codimTwoPL` | [Lean file](../../papers/1502.00947/TverbergCounterexamples/Counterexample.lean) | [Audit](../../papers/1502.00947/Audit.lean) |
| `TverbergCounterexamples.amsw_almost_embedding` | [Lean file](../../papers/1502.00947/TverbergCounterexamples/Counterexample.lean) | [Audit](../../papers/1502.00947/Audit.lean) |
| `TverbergCounterexamples.amsw_almost_embedding_of_integer` | [Lean file](../../papers/1502.00947/TverbergCounterexamples/IntegerAlmostEmbedding.lean) | [Audit](../../papers/1502.00947/Audit.lean) |

## Differences from the paper

Theorems 1.1 and 1.3(a) use a dimension upper bound and continuous realization maps; the available
typeclass CodimTwoPL is named explicitly in the declaration but instantiated in the collection.

For Theorem 1.5 the extra IsStrongGP premise requires a reading; do not treat it as equivalent to
general position before review.

The instance argument [CodimTwoPL D] is the surgery of intersection in ℝ^D (the PL input C1 of
papers/2612.02152, a strengthened form of the paper's Lemma 2.1(a)); the global instance
TverbergCounterexamples.codimTwoPL proves it for every D, so the statements are unconditional.

Theorem 1.1: the simplex is the standard simplex in ℝ^{(r−1)(d+1)+1}; the first sentence of the
theorem (an almost 6-embedding of Δ₇₀ in ℝ¹³) is the case r = 6, d = 13.

Theorem 1.3(a) is a stronger form: every finite complex K (a Cx N) has a map |K| → ℝ^{kr} sending no
r pairwise disjoint faces of dimension at most k(r−1) to sets with a common point; for a
k(r−1)-dimensional complex this is an almost r-embedding.

Theorem 1.5: a ℤ-almost r-embedding is encoded as a PL map in general position for the cells of the
deleted product (TopComb.IsGP), in strong general position (TopComb.IsStrongGP: the m-fold
multiple-point sets have the expected dimension), whose algebraic intersection number
TopComb.interNum vanishes on every cell σ₁ × ⋯ × σ_r of dimension kr(r−1); the paper defines
ℤ-almost r-embeddings for PL maps in general position (arXiv v5, p. 3). The conclusion is a stronger
form: the almost r-embedding is again in general and in strong general position.


## Not formalized

- Theorem 1.3(b) (polynomial-time decidability) and Theorem 1.6 (a 2-complex that is ℤ-almost
  2-embeddable but not almost 2-embeddable in ℝ⁴) are not formalized.
- The disjunction theorems of §1.2 and the classification of ornaments of §1.3 (Theorems 1.13–1.14)
  are not stated; individual local/global disjunction statements not reviewed.

## Sources consulted

- https://arxiv.org/pdf/1511.03501 (Theorems 1.1, 1.3, 1.5, 1.6, 1.9–1.14)
- https://research-explorer.ista.ac.at/record/10220 (published metadata and DOI)
- https://arxiv.org/pdf/1511.03501v5 (Theorems 1.1, 1.3, 1.5 and the definition of ℤ-almost
  r-embeddings, pp. 2–3, compared 2026-12-18)
- https://export.arxiv.org/api/query?id_list=1511.03501 (journal reference and DOI)
