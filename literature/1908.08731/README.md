# Stronger counterexamples to the topological Tverberg conjecture

S. Avvakumov, R. Karasev, A. Skopenkov, *Stronger counterexamples to the topological Tverberg
conjecture*, Combinatorica 43 (2023), 717–727.

Source: arXiv:1908.08731 — https://arxiv.org/abs/1908.08731

Formalized in this collection; the authors of the paper were not involved.

Extends the counterexamples to the topological Tverberg conjecture and the r-fold van Kampen–Flores
conjecture, using dimension-independent equivariant maps for symmetric groups of non-prime-power
degree. Theorems 1.1, 1.4, 2.2, Corollary 1.3(a,b) and numerical example in Remark 1.2(c).

Formalization: TverbergCounterexamples (papers/1502.00947); TopComb.AKS and AdmissiblePrescribable..

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TverbergCounterexamples.aks_stronger_counterexample` | proved | Lean's ((d+2+r)/(r+1)) is the ceiling of (d+2)/(r+1); the vertex count is N+1. Uses Nat arithmetic, r≥2 and not a prime power, with CodimTwoPL instance provided. |
| Theorem 1.4 | `TverbergCounterexamples.aks_almost_embedding` | proved | Maps the k-skeleton of any finite complex into ℝ^(k+(k+2+r)/r), the printed dimension k+ceil((k+3)/r), with no r-fold coincidence for faces of dimension ≤ k. |
| Corollary 1.3(a) | `TverbergCounterexamples.aks_cor_a` | proved | For q≥r+2 and d=(r+1)q−1, obtains an almost r-embedding of Δ_((d+1)(r−1)) into ℝ^(d−1). |
| Corollary 1.3(b) | `TverbergCounterexamples.aks_cor_b` | proved | For s,d natural, d≥(s+2)r², obtains an almost r-embedding of Δ_((d+1)(r−1)) into ℝ^(d−s). Negative s in print gives no improvement and is not separately stated. |
| Remark 1.2(c) | `TverbergCounterexamples.aks_six_fiftyfour` | proved | Numerical example Δ_280→ℝ^54 at r=6. |
| Theorem 2.2 | `TopComb.AKS.exists_srMap_offDiag_of_not_isPrimePow` | proved | AKSStatement quantifies over finite vertex sets with symmetric group action and finite invariant simplicial complexes, free in the sense of no nonidentity stabilizer of a nonempty face. Maps into 2-column coordinates not all equal. These model the printed free finite complexes. |
| Theorem 2.2 (deleted products, off-diagonal target) | `TopComb.AKS.exists_srMap_X_offDiag_of_not_isPrimePow` | proved-weaker | For r ≥ 2 not a prime power, an 𝔖_r-map from the deleted product of the k-skeleton of Δ_N to the r-tuples of points of ℝ² that are not all equal; Theorem 2.2 applied to deleted products. |
| Theorem 2.2 (deleted products, sphere target) | `TopComb.AKS.exists_srMap_X_SW_of_not_isPrimePow` | proved-weaker | For r ≥ 2 not a prime power and every d ≥ 2, an 𝔖_r-map from the same deleted product to the unit sphere S(W_r^{⊕d}). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TverbergCounterexamples.aks_stronger_counterexample` | [Lean file](../../papers/1502.00947/TverbergCounterexamples/AKS.lean) | [Audit](../../papers/1502.00947/Audit.lean) |
| `TverbergCounterexamples.aks_almost_embedding` | [Lean file](../../papers/1502.00947/TverbergCounterexamples/AKS.lean) | [Audit](../../papers/1502.00947/Audit.lean) |
| `TverbergCounterexamples.aks_cor_a` | [Lean file](../../papers/1502.00947/TverbergCounterexamples/AKS.lean) | [Audit](../../papers/1502.00947/Audit.lean) |
| `TverbergCounterexamples.aks_cor_b` | [Lean file](../../papers/1502.00947/TverbergCounterexamples/AKS.lean) | [Audit](../../papers/1502.00947/Audit.lean) |
| `TverbergCounterexamples.aks_six_fiftyfour` | [Lean file](../../papers/1502.00947/TverbergCounterexamples/AKS.lean) | [Audit](../../papers/1502.00947/Audit.lean) |
| `TopComb.AKS.exists_srMap_offDiag_of_not_isPrimePow` | [Lean file](../../lib/TopComb/AKS/General.lean) | [Audit](../../lib/Audit/Equivariant.lean) |
| `TopComb.AKS.exists_srMap_X_offDiag_of_not_isPrimePow` | [Lean file](../../lib/TopComb/AKS/DeletedProduct.lean) | [Audit](../../lib/Audit/AKSDeletedProduct.lean) |
| `TopComb.AKS.exists_srMap_X_SW_of_not_isPrimePow` | [Lean file](../../lib/TopComb/AKS/DeletedProduct.lean) | [Audit](../../lib/Audit/AKSDeletedProduct.lean) |

## Differences from the paper

Ceilings use natural-number division; finite abstract complexes use coordinates on their standard
realizations.

Theorem 2.2 is phrased for simplicial actions on finite complexes; general free complexes need an
explicit comparison if broader than this encoding.

Corollary 1.3(b) takes s∈ℕ; negative s is not needed for a strengthening.

The statements of papers/1502.00947 carry an instance argument [CodimTwoPL D] (the surgery of
intersection in ℝ^D, the PL input C1 of papers/2612.02152); the global instance
TverbergCounterexamples.codimTwoPL proves it for every D, so the statements are unconditional.

Theorem 1.1 holds for every natural number d, with N computed by truncated subtraction; Corollary
1.3(a) writes d − 1 as (r+1)q − 1 − 1 and (d+1)(r−1) as ((r+1)q − 1 + 1)(r−1).

Theorem 1.4 is a stronger form: every finite complex K (a Cx N) has a map |K| → ℝ^{k+⌈(k+3)/r⌉}
sending no r pairwise disjoint faces of dimension at most k to sets with a common point; for a
k-complex this is an almost r-embedding.

Theorem 2.2: a complex with a free Σ_r-action is encoded as a finite set of nonempty subsets of a
finite vertex type, closed under nonempty subsets, with an action that maps faces to faces and fixes
no face except by the identity; this is a simplicial action free on the realization. The map is
continuous on |K|, equivariant, and takes values in the r-tuples of points of ℝ² that are not all
equal.


## Not formalized

- The lemmas and the proposition of §3 (steps of the proof of Theorem 2.2) are not stated
  separately.
- Lemma 2.1 (Constraint) and Theorem 2.4 (Mabillard–Wagner) are quoted in the paper and not listed
  here; for the latter see the record for arXiv:1601.00876.

## Sources consulted

- https://arxiv.org/pdf/1908.08731 (v4, Theorems 1.1, 1.4, 2.2 and Corollary 1.3)
- https://doi.org/10.1007/s00493-023-00031-w
- https://export.arxiv.org/api/query?id_list=1908.08731 (journal reference Combinatorica 43 (2023),
  717–727)
