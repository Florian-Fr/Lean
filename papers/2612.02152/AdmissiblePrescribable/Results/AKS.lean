module

public import TopComb.AKS.General
public import AdmissiblePrescribable.Results.Volovikov
public import AdmissiblePrescribable.Results.HocolimBK
public import AdmissiblePrescribable.Results.Codim2Cited
public import AdmissiblePrescribable.Results.Codim3
public import AdmissiblePrescribable.Results.MWSplit

@[expose] public section

/-!
# Results with (AKS) discharged

`AKS.exists_srMap_offDiag_of_not_isPrimePow : ∀ r, AKSStatement r` proves [AKS, Thm. 2.2]. The
results below are the earlier ones with the hypothesis `AKSStatement r` removed.

* `theorem_1_3_unconditional`, `theorem_1_3_unconditional_bk`: **Theorem 1.3** without
  inputs;
* `exists_srMap_caseB_noAKS`: Prop. 7.1;
* `theorem_1_4_a_noAKS`, `theorem_1_2_ii_a_noAKS`, `not_topAPConjecture_of_MW_6_18`: from
  `MWInput` only;
* `theorem_1_4_b_cited_noAKS`, `theorem_1_2_ii_b_cited_noAKS`,
  `theorem_7_2_of_not_isPrimePow_cited_noAKS`, `not_topAPConjecture_6_18_cited`: from
  `Codim2Inputs` only.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

variable {r d N : ℕ}

/-- **Theorem 1.3** [paper], unconditional: for `r ≥ 2`, `d ≥ 3`, `0 ≤ d₁ ≤ ⋯ ≤ d_r ≤ d` and
`N ≥ r(d + 2)`, there is no `𝔖_r`-map `hocolim(G) → S(W_r^{⊕d})` iff
`dim hocolim(G) ≥ (r - 1)d` and `r` is a prime power.

Superseded by `Final.theorem_1_3` (`Results/Final.lean`), the final form. -/
theorem theorem_1_3_unconditional (hr : 2 ≤ r) (hd : 3 ≤ d) (dd : Fin r → ℕ)
    (hmono : Monotone dd) (hle : ∀ i, dd i ≤ d) (hN : r * (d + 2) ≤ N) :
    (¬ ∃ f, IsSrMap hAct tupAct (Hocolim r N dd) (SW r d) f) ↔
      (((r - 1) * d : ℕ) ≤ cellDim r N dd ∧ IsPrimePow r) :=
  theorem_1_3' hr hd dd hmono hle hN (AKS.exists_srMap_offDiag_of_not_isPrimePow r)

/-- **Theorem 1.3**, unconditional, for the paper's model of `hocolim(G)`.

Superseded by `Final.theorem_1_3_bk` (`Results/Final.lean`), the final form. -/
theorem theorem_1_3_unconditional_bk (hr : 2 ≤ r) (hd : 3 ≤ d) (dd : Fin r → ℕ)
    (hmono : Monotone dd) (hle : ∀ i, dd i ≤ d) (hN : r * (d + 2) ≤ N) :
    (¬ ∃ f : HocolimG r N dd → (Fin r → Fin d → ℝ), Continuous f ∧ (∀ z, f z ∈ SW r d) ∧
        ∀ π z, f (bkAct r N dd π z) = tupAct π (f z)) ↔
      (((r - 1) * d : ℕ) ≤ cellDim r N dd ∧ IsPrimePow r) :=
  theorem_1_3'_bk hr hd dd hmono hle hN (AKS.exists_srMap_offDiag_of_not_isPrimePow r)

/-- **Proposition 7.1 (Case B)**, unconditional. -/
theorem exists_srMap_caseB_noAKS (hr : 2 ≤ r) (hd : 3 ≤ d) (dd : Fin r → ℕ)
    (hnpp : ¬ IsPrimePow r) :
    ∃ f : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap hAct tupAct (Hocolim r N dd) (Wne r d) f :=
  exists_srMap_caseB hr hd dd hnpp (AKS.exists_srMap_offDiag_of_not_isPrimePow r)

/-- **Theorem 1.4 (a)** from `MWInput` only.

Superseded by `Final.theorem_1_4_a` (`Results/Final.lean`), the final form. -/
theorem theorem_1_4_a_noAKS (mw : MWInput r d) (hr : 2 ≤ r) (hd : 5 ≤ d)
    {dd : Fin r → ℕ} (hadm : Admissible r d dd) (hrange : ∀ i, (r + 1) * dd i + 3 ≤ r * d)
    (h : ¬ IsPrimePow r ∨ ¬ Admissible r d (dhat dd)) :
    ¬ TopPrescribable r d dd :=
  theorem_1_4_a mw (AKS.exists_srMap_offDiag_of_not_isPrimePow r) hr hd hadm hrange h

/-- **Theorem 1.2 (ii.a)** from `MWInput` only.

Superseded by `Final.theorem_1_2_ii_a` (`Results/Final.lean`), the final form. -/
theorem theorem_1_2_ii_a_noAKS (mw : MWInput r d) (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hadm : Admissible r d dd) (hrange : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d)
    (h : ¬ Admissible r d (dhat dd) ∨ ¬ IsPrimePow r) :
    ¬ TopPrescribable r d dd :=
  theorem_1_2_ii_a mw (AKS.exists_srMap_offDiag_of_not_isPrimePow r) hr hadm hrange h

/-- The counterexample `r = 6`, `d = 18`, `(15, …, 15)` from `MWInput 6 18` only.

Superseded by `Final.not_topAPConjecture_6_18` (`Results/Final.lean`), the final form. -/
theorem not_topAPConjecture_of_MW_6_18 (mw : MWInput 6 18) : ¬ TopAPConjecture :=
  not_topAPConjecture_of_MW_AKS_6_18 mw (AKS.exists_srMap_offDiag_of_not_isPrimePow 6)

/-- The counterexample `r = 6`, `d = 18`, `(15, …, 15)` from `Codim2Inputs 6 18` only.

Superseded by `Final.not_topAPConjecture_6_18` (`Results/Final.lean`), the final form. -/
theorem not_topAPConjecture_6_18_cited (h : Codim2Inputs 6 18) : ¬ TopAPConjecture :=
  not_topAPConjecture_AKS_6_18_cited h (AKS.exists_srMap_offDiag_of_not_isPrimePow 6)

/-- [paper, remark after Thm. 7.2] from `Codim2Inputs` only.

Superseded by `Final.theorem_7_2_of_not_isPrimePow` (`Results/Final.lean`), the final form. -/
theorem theorem_7_2_of_not_isPrimePow_cited_noAKS (h : Codim2Inputs r d) (hr : 2 ≤ r)
    (hnpp : ¬ IsPrimePow r) {dd : Fin r → ℕ} (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d)
    (h3 : ∃ i, 3 ≤ dd i) (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_7_2_of_not_isPrimePow_cited h (AKS.exists_srMap_offDiag_of_not_isPrimePow r) hr hnpp hmono
    hdd h3 hsum K

/-- **Theorem 1.4 (b)** from `Codim2Inputs` only.

Superseded by `Final.theorem_1_4_b` (`Results/Final.lean`), the final form. -/
theorem theorem_1_4_b_cited_noAKS (h : Codim2Inputs r d) (hr : 2 ≤ r) (hd : 5 ≤ d)
    {dd : Fin r → ℕ} (hadm : Admissible r d dd) (hrange : ∀ i, dd i + 2 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hnot : ¬ IsPrimePow r ∨ ¬ Admissible r d (dhat dd)) :
    ¬ TopPrescribable r d dd :=
  theorem_1_4_b_cited h (AKS.exists_srMap_offDiag_of_not_isPrimePow r) hr hd hadm hrange hsum hnot

/-- **Theorem 1.2 (ii.b)** from `Codim2Inputs` only.

Superseded by `Final.theorem_1_2_ii_b` (`Results/Final.lean`), the final form. -/
theorem theorem_1_2_ii_b_cited_noAKS (h : Codim2Inputs r d) (hr : 2 ≤ r)
    {dd : Fin r → ℕ} (hadm : Admissible r d dd) (hrange : ∀ i, 2 ≤ dd i ∧ dd i + 2 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hnot : ¬ Admissible r d (dhat dd) ∨ ¬ IsPrimePow r) :
    ¬ TopPrescribable r d dd :=
  theorem_1_2_ii_b_cited h (AKS.exists_srMap_offDiag_of_not_isPrimePow r) hr hadm hrange hsum hnot

end AdmissiblePrescribable
