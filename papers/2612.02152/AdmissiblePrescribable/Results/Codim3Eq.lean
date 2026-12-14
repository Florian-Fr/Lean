module

public import AdmissiblePrescribable.Results.AKS
public import AdmissiblePrescribable.Results.CoreLemma

@[expose] public section

/-!
# The `w = 0` cases of the codimension-3 results without `MWInput`

Let `w = ∑ dᵢ - (r - 1)d`. The results of `Results/Codim3.lean` take `MWInput r d`, which
`mwInput_of_parts` proves from `MWPosInput` (the case `w > 0`) and the codimension-2 inputs. In
the case `w = 0` (`∑ dᵢ = (r - 1)d`) they need no `MWPosInput`:
`exists_noCoincidence_of_sum_eq` proves the "if" direction of Theorem 4.3 there from
`PLApproxStatement`, `ObstructionStatement`, `DifferenceCochainStatement` and
`GlobalDisjunctionStmt3`, all of which `Codim2Inputs` provides, and `Codim2Inputs.of_C` builds from
C1♭, C4′, C5.

* `theorem_4_3_eq`, `theorem_1_6_a_eq`: Theorem 4.3 / 1.6 (a) for `∑ dᵢ = (r - 1)d`;
* `theorem_4_2_eq`: Theorem 4.2 for `∑ dᵢ = (r - 1)d`;
* `theorem_1_4_a_eq`, `theorem_1_2_ii_a_eq`: Theorems 1.4 (a) and 1.2 (ii.a) for
  `∑ dᵢ = (r - 1)d`;
* the `_C` variants: the same from C1♭, C4′, C5 only.

So `MWPosInput` is needed only for the instances with `∑ dᵢ > (r - 1)d`. (For
`∑ dᵢ < (r - 1)d`, Theorems 1.4 (a) and 1.2 (ii.a) are vacuous, since an admissible tuple has
`∑ dᵢ ≥ (r - 1)d`, and Theorem 4.3 holds by general position, `exists_noCoincidence_of_sum_lt`.)
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

variable {r d : ℕ}

namespace Codim2Inputs

/-- **The "if" direction of Theorem 4.3 for `w = 0`**, from the codimension-2 inputs
(`exists_noCoincidence_of_sum_eq`). -/
theorem exists_noCoincidence_of_sum_eq (h : Codim2Inputs r d) (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (hsum : ∑ i, dd i = (r - 1) * d)
    {N : ℕ} (K : Cx N)
    (hg : ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  AdmissiblePrescribable.exists_noCoincidence_of_sum_eq h.pl h.ob h.dc h.globalDisjunctionStmt3
    hr hdd hsum K hg

/-- The `w = 0` case for the full simplex. -/
theorem exists_noCoincidence_simplex_eq (h : Codim2Inputs r d) (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (hsum : ∑ i, dd i = (r - 1) * d)
    {N : ℕ}
    (hg : ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (PiSet r N dd) (SW r d) g) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ → ¬ ImagesMeet f σ := by
  rw [← PiK_full] at hg
  obtain ⟨f, hf, hno⟩ := h.exists_noCoincidence_of_sum_eq hr hdd hsum (Cx.full N) hg
  rw [Cx.full_space] at hf
  exact ⟨f, hf, fun σ hσ => hno σ hσ fun i => (hσ.1 i).1⟩

/-- `not_topPrescribable_of_srMap` for `w = 0`, from the codimension-2 inputs. -/
theorem not_topPrescribable_of_srMap_eq (h : Codim2Inputs r d) (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (hsum : ∑ i, dd i = (r - 1) * d)
    (hg : ∀ N : ℕ, ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (PiSet r N dd) (SW r d) g) :
    ¬ TopPrescribable r d dd := by
  rintro ⟨N, hN⟩
  obtain ⟨f, hf, hno⟩ := h.exists_noCoincidence_simplex_eq hr hdd hsum (hg N)
  obtain ⟨σ, hσ, hm⟩ := hN f hf
  exact hno σ hσ hm

end Codim2Inputs

/-- **Theorem 4.3 for `∑ dᵢ = (r - 1)d`** from the codimension-2 inputs, without `MWInput`.

Superseded by `Final.theorem_4_3_eq` (`Results/Final.lean`), the final form. -/
theorem theorem_4_3_eq (h : Codim2Inputs r d) (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (hsum : ∑ i, dd i = (r - 1) * d)
    {N : ℕ} (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f := by
  refine ⟨h.exists_noCoincidence_of_sum_eq hr hdd hsum K, ?_⟩
  rintro ⟨f, hf, hno⟩
  exact exists_srMap_of_noCoincidence K dd hf hno

/-- **Theorem 1.6 (a) for `∑ dᵢ = (r - 1)d`** from the codimension-2 inputs, without
`MWInput`.

Superseded by `Final.theorem_1_6_a_eq` (`Results/Final.lean`), the final form. -/
theorem theorem_1_6_a_eq (h : Codim2Inputs r d) (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (hsum : ∑ i, dd i = (r - 1) * d)
    {N : ℕ} (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_4_3_eq h hr hdd hsum K

/-- **Theorem 4.2 for `∑ dᵢ = (r - 1)d`** from the codimension-2 inputs, without `MWInput`.

Superseded by `Final.theorem_4_2` (`Results/Final.lean`), the final form. -/
theorem theorem_4_2_eq (h : Codim2Inputs r d) (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (hsum : ∑ i, dd i = (r - 1) * d)
    (hhat : ∑ i, dhat dd i < (r - 1) * d) (N : ℕ) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ → ¬ ImagesMeet f σ :=
  h.exists_noCoincidence_simplex_eq hr hdd hsum (theorem_3_1 hr hhat)

/-- **Theorem 1.4 (a) for `∑ dᵢ = (r - 1)d`** from the codimension-2 inputs, without `MWInput`
or `AKSStatement`.

Superseded by `Final.theorem_1_4_a_eq` (`Results/Final.lean`), the final form. -/
theorem theorem_1_4_a_eq (h : Codim2Inputs r d) (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ}
    (hadm : Admissible r d dd) (hrange : ∀ i, (r + 1) * dd i + 3 ≤ r * d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hnot : ¬ IsPrimePow r ∨ ¬ Admissible r d (dhat dd)) :
    ¬ TopPrescribable r d dd := by
  have hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d := fun i =>
    ⟨le_trans (by omega) (hadm.2.1 i).1, hrange i⟩
  have h' : ∑ i, dhat dd i < (r - 1) * d ∨ ¬ IsPrimePow r :=
    hnot.symm.imp_left (sum_dhat_lt_of_not_admissible hadm)
  exact h.not_topPrescribable_of_srMap_eq hr hdd hsum fun N =>
    exists_srMap_PiSet_SW (N := N) hr (by omega) h' (AKS.exists_srMap_offDiag_of_not_isPrimePow r)

/-- **Theorem 1.2 (ii.a) for `∑ dᵢ = (r - 1)d`** from the codimension-2 inputs, without
`MWInput` or `AKSStatement`.

Superseded by `Final.theorem_1_2_ii_a_eq` (`Results/Final.lean`), the final form. -/
theorem theorem_1_2_ii_a_eq (h : Codim2Inputs r d) (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hadm : Admissible r d dd) (hrange : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hnot : ¬ Admissible r d (dhat dd) ∨ ¬ IsPrimePow r) :
    ¬ TopPrescribable r d dd := by
  have h3r := (mwRange_of_sum_eq hr (fun i => (hrange i).2) hsum).1
  have h' : ∑ i, dhat dd i < (r - 1) * d ∨ ¬ IsPrimePow r :=
    hnot.imp_left (sum_dhat_lt_of_not_admissible hadm)
  exact h.not_topPrescribable_of_srMap_eq hr hrange hsum fun N =>
    exists_srMap_PiSet_SW (N := N) hr (by omega) h' (AKS.exists_srMap_offDiag_of_not_isPrimePow r)

/-! ### From C1♭, C4′, C5 only -/

section C

variable (surgery : SurgeryCone d) (gpExtend : GPExtendStatement d)
  (gpApproxRel : GPApproxRelStatement d)

include surgery gpExtend gpApproxRel

/-- `theorem_4_3_eq` from C1♭, C4′, C5 only.

Superseded by `Final.theorem_4_3_eq` (`Results/Final.lean`), the final form. -/
theorem theorem_4_3_eq_C (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (hsum : ∑ i, dd i = (r - 1) * d)
    {N : ℕ} (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_4_3_eq (Codim2Inputs.of_C surgery gpExtend gpApproxRel) hr hdd hsum K

/-- `theorem_1_6_a_eq` from C1♭, C4′, C5 only.

Superseded by `Final.theorem_1_6_a_eq` (`Results/Final.lean`), the final form. -/
theorem theorem_1_6_a_eq_C (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (hsum : ∑ i, dd i = (r - 1) * d)
    {N : ℕ} (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_1_6_a_eq (Codim2Inputs.of_C surgery gpExtend gpApproxRel) hr hdd hsum K

/-- `theorem_4_2_eq` from C1♭, C4′, C5 only.

Superseded by `Final.theorem_4_2` (`Results/Final.lean`), the final form. -/
theorem theorem_4_2_eq_C (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (hsum : ∑ i, dd i = (r - 1) * d)
    (hhat : ∑ i, dhat dd i < (r - 1) * d) (N : ℕ) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ → ¬ ImagesMeet f σ :=
  theorem_4_2_eq (Codim2Inputs.of_C surgery gpExtend gpApproxRel) hr hdd hsum hhat N

/-- `theorem_1_4_a_eq` from C1♭, C4′, C5 only.

Superseded by `Final.theorem_1_4_a_eq` (`Results/Final.lean`), the final form. -/
theorem theorem_1_4_a_eq_C (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ}
    (hadm : Admissible r d dd) (hrange : ∀ i, (r + 1) * dd i + 3 ≤ r * d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hnot : ¬ IsPrimePow r ∨ ¬ Admissible r d (dhat dd)) :
    ¬ TopPrescribable r d dd :=
  theorem_1_4_a_eq (Codim2Inputs.of_C surgery gpExtend gpApproxRel) hr hd hadm hrange
    hsum hnot

/-- `theorem_1_2_ii_a_eq` from C1♭, C4′, C5 only.

Superseded by `Final.theorem_1_2_ii_a_eq` (`Results/Final.lean`), the final form. -/
theorem theorem_1_2_ii_a_eq_C (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hadm : Admissible r d dd) (hrange : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hnot : ¬ Admissible r d (dhat dd) ∨ ¬ IsPrimePow r) :
    ¬ TopPrescribable r d dd :=
  theorem_1_2_ii_a_eq (Codim2Inputs.of_C surgery gpExtend gpApproxRel) hr hadm hrange
    hsum hnot

end C

end AdmissiblePrescribable

end
