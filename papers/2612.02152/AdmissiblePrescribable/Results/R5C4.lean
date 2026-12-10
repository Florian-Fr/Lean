module

public import AdmissiblePrescribable.Results.R5
public import AdmissiblePrescribable.PLGen.C4
public import AdmissiblePrescribable.Results.Codim3Eq

@[expose] public section

/-!
# C4′ proved: Theorems 7.1 and 1.6 (b) from C1♭

`gpExtendInput d : GPExtendInput d` (`PLGen/C4.lean`) proves C4′ from the relative Core Lemma
(`RelCore/`), as `gpApproxRelInput` (`Results/R5.lean`) proves C5. The theorems therefore need
only C1♭ (`SurgeryCone`; C2♭ is proved, `whitneyCone`): `Codim2Inputs.of_C12`,
`theorem_7_1_C12`, `theorem_1_6_b_C12`, and the `w = 0` instances of `Results/Codim3Eq.lean`
(`theorem_4_3_eq_C12`, …). (Every `*_cited` corollary of `Results/Codim2Cited.lean` follows from
`Codim2Inputs.of_C12`.) C1♭ is proved too (`surgeryCone`), and `Results/Final.lean` applies
`Codim2Inputs.of_C12 (surgeryCone d)`.
-/

open Finset

namespace AdmissiblePrescribable

/-- **C4′** (extension into a PL ball in general position), proved. -/
theorem gpExtendInput (d : ℕ) : GPExtendInput d :=
  PLGen.gpExtendInput d

/-- `Codim2Inputs` from C1♭ (`SurgeryCone`) alone. -/
theorem Codim2Inputs.of_C12 {r d : ℕ} (surgery : SurgeryCone d) :
    Codim2Inputs r d :=
  Codim2Inputs.of_C124 surgery (gpExtendInput d)

/-- **Theorem 7.1** from the PL input C1♭ only.

Superseded by `Final.theorem_7_1` (`Results/Final.lean`), the final form. -/
theorem theorem_7_1_C12 {r N d : ℕ} (surgery : SurgeryCone d)
    (hr : 2 ≤ r) {dd : Fin r → ℕ} (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d)
    (h3 : ∃ i, 3 ≤ dd i) (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    (∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidenceEq K dd f) ↔
      ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g :=
  theorem_7_1_C124 surgery (gpExtendInput d) hr hmono hdd h3 hsum K

/-- **Theorem 1.6 (b)** from the PL input C1♭ only.

Superseded by `Final.theorem_1_6_b` (`Results/Final.lean`), the final form. -/
theorem theorem_1_6_b_C12 {r N d : ℕ} (surgery : SurgeryCone d)
    (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ} (hmono : Monotone dd)
    (hdd : ∀ i, 2 ≤ dd i ∧ dd i + 2 ≤ d) (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_1_6_b_C124 surgery (gpExtendInput d) hr hd hmono hdd hsum K

section C12

variable {r d : ℕ} (surgery : SurgeryCone d)
include surgery

/-- `theorem_4_3_eq` from C1♭ only.

Superseded by `Final.theorem_4_3_eq` (`Results/Final.lean`), the final form. -/
theorem theorem_4_3_eq_C12 (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (hsum : ∑ i, dd i = (r - 1) * d)
    {N : ℕ} (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_4_3_eq (Codim2Inputs.of_C12 surgery) hr hdd hsum K

/-- `theorem_1_6_a_eq` from C1♭ only.

Superseded by `Final.theorem_1_6_a_eq` (`Results/Final.lean`), the final form. -/
theorem theorem_1_6_a_eq_C12 (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (hsum : ∑ i, dd i = (r - 1) * d)
    {N : ℕ} (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_1_6_a_eq (Codim2Inputs.of_C12 surgery) hr hdd hsum K

/-- `theorem_4_2_eq` from C1♭ only.

Superseded by `Final.theorem_4_2` (`Results/Final.lean`), the final form. -/
theorem theorem_4_2_eq_C12 (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (hsum : ∑ i, dd i = (r - 1) * d)
    (hhat : ∑ i, dhat dd i < (r - 1) * d) (N : ℕ) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ → ¬ ImagesMeet f σ :=
  theorem_4_2_eq (Codim2Inputs.of_C12 surgery) hr hdd hsum hhat N

/-- `theorem_1_4_a_eq` from C1♭ only.

Superseded by `Final.theorem_1_4_a_eq` (`Results/Final.lean`), the final form. -/
theorem theorem_1_4_a_eq_C12 (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ}
    (hadm : Admissible r d dd) (hrange : ∀ i, (r + 1) * dd i + 3 ≤ r * d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hnot : ¬ IsPrimePow r ∨ ¬ Admissible r d (dhat dd)) :
    ¬ TopPrescribable r d dd :=
  theorem_1_4_a_eq (Codim2Inputs.of_C12 surgery) hr hd hadm hrange hsum hnot

/-- `theorem_1_2_ii_a_eq` from C1♭ only.

Superseded by `Final.theorem_1_2_ii_a_eq` (`Results/Final.lean`), the final form. -/
theorem theorem_1_2_ii_a_eq_C12 (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hadm : Admissible r d dd) (hrange : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hnot : ¬ Admissible r d (dhat dd) ∨ ¬ IsPrimePow r) :
    ¬ TopPrescribable r d dd :=
  theorem_1_2_ii_a_eq (Codim2Inputs.of_C12 surgery) hr hadm hrange hsum hnot

end C12

end AdmissiblePrescribable

end
