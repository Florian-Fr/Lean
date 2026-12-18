# Eliminating higher-multiplicity intersections in the metastable dimension range

Arkadiy Skopenkov, *Eliminating higher-multiplicity intersections in the metastable dimension
range*, arXiv preprint (v5, 30 August 2022) (2017).

Source: arXiv:1704.00143 — https://arxiv.org/abs/1704.00143

Formalized in this collection; the authors of the paper were not involved.

The positive-dimensional r-fold Whitney trick and realization/disjunction results in the metastable
range. Absolute existence statement for prescribed-dimensional tuples.

Formalization: TopComb MW library; paper package 2612.02152.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 4.1 (absolute disjunction consequence) | `TopComb.mwPosInput` | proved-weaker | MWPosInput quantifies r,d≥2, dd_i≥2 with (r+1)dd_i+3≤rd and positive intersection dimension; existence of an equivariant map on PiK K dd implies a continuous no-coincidence map. The printed theorem allows arbitrary cellular E₀⊂E₁ and includes a homotopy realizing the given equivariant map. |
| Theorem 1.4, “if” part, k ≥ 2 | `AdmissiblePrescribable.MWPos.mwInput_all` | proved-weaker | TopComb.MWInput r d for all r, d: the statement of mwPosInput without the condition Σdᵢ > (r−1)d. With all dᵢ = k and K a k-complex, Π_r^{k,…,k}(K) is the deleted product and the conclusion is an almost r-embedding, so this is the “if” part of Theorem 1.4 for k ≥ 2, for an arbitrary complex with the dimension restrictions. The case Σdᵢ = (r−1)d comes from the package’s cone construction and Σdᵢ < (r−1)d from general position. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.mwPosInput` | [Lean file](../../lib/TopComb/MW/Main/LMLFinal.lean) | [Audit](../../lib/Audit/LML.lean) |
| `AdmissiblePrescribable.MWPos.mwInput_all` | [Lean file](../../papers/2612.02152/AdmissiblePrescribable/MWPos/LMLFinal.lean) | [Audit](../../papers/2612.02152/Audit.lean) |

## Differences from the paper

The Lean conclusion is existence, not the full relative realization with prescribed homotopy. It
uses finite simplex subcomplexes and a separate dimension vector; the positive-intersection range is
explicit.

In mwPosInput, K is a set of faces of a simplex Δ_N, Π_r^{d₁,…,d_r}(K) is the space of r-tuples of
points of faces of K with pairwise disjoint supports, the i-th of dimension ≤ dᵢ, and the target
S(W_r^{⊕d}) is an 𝔖_r-equivariant deformation retract of ℝ^{d×r} − diag_r. It is Theorem 4.1 for E₀
= ∅ and E₁ = Π_r^{d₁,…,d_r}(K), applied to sk_k(K) with k = max dᵢ; the extra hypotheses dᵢ ≥ 2 and
Σdᵢ > (r−1)d restrict to the range where general-position r-fold intersections have positive
dimension.


## Not formalized

- General relative E₀,E₁, homotopy clause (4.1.3), disk disjunction and local realization statements
  in §§1–3 not mapped.
- The cases k ≤ 1 of Theorem 1.4; the Metastable Local Disjunction Theorem 1.3, Theorem 1.2 and the
  Metastable Local Realization Theorems 3.1 and 3.2 as separate statements. Lemma 4.2 is formalized
  in a form adapted to its use in the proof (TopComb.MW.ballLemmaStmt) that was not compared with
  the printed statement.

## Sources consulted

- https://arxiv.org/pdf/1704.00143 (v5, Theorem 4.1 and Lemma 4.2)
- https://arxiv.org/abs/1704.00143v5 (Theorems 1.4 and 4.1 compared; no journal version in the arXiv
  metadata)
