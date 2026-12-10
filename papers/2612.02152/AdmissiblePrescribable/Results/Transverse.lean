module

public import AdmissiblePrescribable.Results.DiffCochain
public import AdmissiblePrescribable.PLApprox.StrongM

@[expose] public section

/-!
# The codimension-2 results from the Core Lemma

`plApprox_of_transverse : TransverseInput d → PLApproxInput r d` (`PLApprox/StrongM.lean`). So
the hypothesis `PLApproxInput` can be replaced everywhere by the Core Lemma `TransverseInput d`
(`PLApprox/Transverse.lean`; proved: `transverseInput`, `Results/CoreLemma.lean`). Lemma 5.1 then
needs only `TransverseInput` (`fingerMove_of_transverse`), and Theorems 7.1 and 1.6 (b) need
`TransverseInput` and the PL inputs C1♭, C4′, C5.
-/

open Finset

namespace AdmissiblePrescribable

/-- **Lemma 5.1** [paper] (`FingerMove`) from the Core Lemma `TransverseInput d` alone. -/
theorem fingerMove_of_transverse {r d : ℕ} (hT : TransverseInput d) : FingerMove r d :=
  fingerMove_of_pl (plApprox_of_transverse hT)

/-- `Codim2Inputs` from the Core Lemma and C1♭, C4′, C5 alone. -/
theorem Codim2Inputs.of_transverse {r d : ℕ} (hT : TransverseInput d) (surgery : SurgeryCone d)
    (gpExtend : GPExtendInput d)
    (gpApproxRel : GPApproxRelInput d) : Codim2Inputs r d :=
  Codim2Inputs.of_pl (plApprox_of_transverse hT) surgery gpExtend gpApproxRel

/-- **Theorem 7.1** from the Core Lemma and C1♭, C4′, C5 only (`theorem_7_1_pl`).

Superseded by `Final.theorem_7_1` (`Results/Final.lean`), the final form. -/
theorem theorem_7_1_transverse {r N d : ℕ} (hT : TransverseInput d) (surgery : SurgeryCone d)
    (gpExtend : GPExtendInput d)
    (gpApproxRel : GPApproxRelInput d) (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d) (h3 : ∃ i, 3 ≤ dd i)
    (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    (∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidenceEq K dd f) ↔
      ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g :=
  theorem_7_1_pl (plApprox_of_transverse hT) surgery gpExtend gpApproxRel hr
    hmono hdd h3 hsum K

/-- **Theorem 1.6 (b)** from the Core Lemma and C1♭, C4′, C5 only (`theorem_1_6_b_pl`).

Superseded by `Final.theorem_1_6_b` (`Results/Final.lean`), the final form. -/
theorem theorem_1_6_b_transverse {r N d : ℕ} (hT : TransverseInput d) (surgery : SurgeryCone d)
    (gpExtend : GPExtendInput d)
    (gpApproxRel : GPApproxRelInput d) (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ}
    (hmono : Monotone dd) (hdd : ∀ i, 2 ≤ dd i ∧ dd i + 2 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_1_6_b_pl (plApprox_of_transverse hT) surgery gpExtend gpApproxRel hr
    hd hmono hdd hsum K

end AdmissiblePrescribable

end
