module

public import AdmissiblePrescribable.Results.CoreLemma
public import AdmissiblePrescribable.PLGen.C5

@[expose] public section

/-!
# C5 proved: Theorems 7.1 and 1.6 (b) from C1♭ and C4′

`gpApproxRelInput d : GPApproxRelInput d` (`PLGen/C5.lean`) proves C5 from the relative Core
Lemma (`RelCore/`). The theorems of `Results/CoreLemma.lean` therefore need only C1♭
(`SurgeryCone`) and C4′ (`GPExtendInput`): `Codim2Inputs.of_C124`, `theorem_7_1_C124`,
`theorem_1_6_b_C124`. (C2♭ is proved too, `whitneyCone`, and is not a hypothesis.)
-/

open Finset

namespace AdmissiblePrescribable

/-- **C5** (relative general-position approximation), proved. -/
theorem gpApproxRelInput (d : ℕ) : GPApproxRelInput d :=
  PLGen.gpApproxRelInput d

/-- `Codim2Inputs` from C1♭ (`SurgeryCone`) and C4′ (`GPExtendInput`). -/
theorem Codim2Inputs.of_C124 {r d : ℕ} (surgery : SurgeryCone d)
    (gpExtend : GPExtendInput d) : Codim2Inputs r d :=
  Codim2Inputs.of_C surgery gpExtend (gpApproxRelInput d)

/-- **Theorem 7.1** from the PL inputs C1♭ and C4′ only.

Superseded by `Final.theorem_7_1` (`Results/Final.lean`), the final form. -/
theorem theorem_7_1_C124 {r N d : ℕ} (surgery : SurgeryCone d)
    (gpExtend : GPExtendInput d)
    (hr : 2 ≤ r) {dd : Fin r → ℕ} (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d)
    (h3 : ∃ i, 3 ≤ dd i) (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    (∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidenceEq K dd f) ↔
      ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g :=
  theorem_7_1_C surgery gpExtend (gpApproxRelInput d) hr hmono hdd h3 hsum K

/-- **Theorem 1.6 (b)** from the PL inputs C1♭ and C4′ only.

Superseded by `Final.theorem_1_6_b` (`Results/Final.lean`), the final form. -/
theorem theorem_1_6_b_C124 {r N d : ℕ} (surgery : SurgeryCone d)
    (gpExtend : GPExtendInput d)
    (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ} (hmono : Monotone dd)
    (hdd : ∀ i, 2 ≤ dd i ∧ dd i + 2 ≤ d) (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_1_6_b_C surgery gpExtend (gpApproxRelInput d) hr hd hmono hdd hsum K

end AdmissiblePrescribable

end
