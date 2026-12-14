module

public import AdmissiblePrescribable.Results.Transverse
public import TopComb.CoreLemma.Main
public import TopComb.PLApprox.Unconditional

@[expose] public section

/-!
# The Core Lemma: `PLApproxStatement` is a theorem

`dense_transverseAt d : TransverseStatement d` is `CoreLemma.coreLemma_dense d`
(`TopComb/CoreLemma/Main.lean`). With `plApprox_of_transverse` (`TopComb/PLApprox/StrongM.lean`)
this proves `PLApproxStatement r d`: `exists_isGP_isStrongGP_approx r d`.

Consequences, with no PL-approximation hypothesis:
* Lemma 5.1 (`FingerMove r d`) is unconditional: `fingerMove_unconditional`;
* `Codim2Inputs r d` follows from C1♭, C4′, C5 alone: `Codim2Inputs.of_C`;
* Theorems 7.1 and 1.6 (b) need only C1♭, C4′, C5: `theorem_7_1_C`, `theorem_1_6_b_C`.

C4′, C5 and C1♭ are proved too (`exists_pl_extension_into_ball`, `exists_gpOn_approx_rel`,
`surgeryCone`).

`dense_transverseAt`, `exists_isGP_isStrongGP_approx` and `fingerMove_unconditional` are in the
library (`TopComb/PLApprox/Unconditional.lean`); this file keeps the consequences for the paper.
-/

open Finset

namespace AdmissiblePrescribable
open TopComb

/-- `Codim2Inputs` from the PL inputs C1♭, C4′, C5 alone. -/
theorem Codim2Inputs.of_C {r d : ℕ} (surgery : SurgeryCone d)
    (gpExtend : GPExtendStatement d) (gpApproxRel : GPApproxRelStatement d) :
    Codim2Inputs r d :=
  Codim2Inputs.of_transverse (dense_transverseAt d) surgery gpExtend gpApproxRel

/-- **Theorem 7.1** from the PL inputs C1♭, C4′, C5 only.

Superseded by `Final.theorem_7_1` (`Results/Final.lean`), the final form. -/
theorem theorem_7_1_C {r N d : ℕ} (surgery : SurgeryCone d)
    (gpExtend : GPExtendStatement d) (gpApproxRel : GPApproxRelStatement d)
    (hr : 2 ≤ r) {dd : Fin r → ℕ} (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d)
    (h3 : ∃ i, 3 ≤ dd i) (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    (∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidenceEq K dd f) ↔
      ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g :=
  theorem_7_1_transverse (dense_transverseAt d) surgery gpExtend gpApproxRel hr
    hmono hdd h3 hsum K

/-- **Theorem 1.6 (b)** from the PL inputs C1♭, C4′, C5 only.

Superseded by `Final.theorem_1_6_b` (`Results/Final.lean`), the final form. -/
theorem theorem_1_6_b_C {r N d : ℕ} (surgery : SurgeryCone d)
    (gpExtend : GPExtendStatement d) (gpApproxRel : GPApproxRelStatement d)
    (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ} (hmono : Monotone dd)
    (hdd : ∀ i, 2 ≤ dd i ∧ dd i + 2 ≤ d) (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_1_6_b_transverse (dense_transverseAt d) surgery gpExtend gpApproxRel hr
    hd hmono hdd hsum K

end AdmissiblePrescribable

end
