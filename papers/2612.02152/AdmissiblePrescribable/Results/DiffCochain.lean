module

public import AdmissiblePrescribable.Results.Codim2Cited
public import TopComb.DiffCochain.Final
public import TopComb.Obstruction.Input
public import TopComb.PLApprox.Unconditional

@[expose] public section

/-!
# The codimension-2 inputs without `DifferenceCochainStatement`

`DifferenceCochainStatement` is a theorem (`exists_difference_cochain`,
`TopComb/DiffCochain/Final.lean`). So Lemma 5.1 needs only `PLApproxStatement` (`fingerMove_of_pl`),
and the bundle `Codim2Inputs` can be built without its `dc` field (`Codim2Inputs.of_noDC`). Every
`_cited` theorem of `Results/Codim2Cited.lean` then holds without `DifferenceCochainStatement`, by
composing it with `Codim2Inputs.of_noDC`.

`ObstructionStatement` is a theorem too (`isEqCoboundary_phi_of_exists_srMap`,
`TopComb/Obstruction/Input.lean`). So `Codim2Inputs.of_pl` builds the bundle from
`PLApproxStatement` and the PL inputs C1♭, C4′, C5 alone. Examples: `theorem_7_1_pl` and
`theorem_1_6_b_pl`.
-/

open Finset

namespace AdmissiblePrescribable
open TopComb

/-- `Codim2Inputs` without the field `dc : DifferenceCochainStatement r d`, which is a theorem. -/
theorem Codim2Inputs.of_noDC {r d : ℕ} (pl : PLApproxStatement r d) (ob : ObstructionStatement r d)
    (surgery : SurgeryCone d) (gpExtend : GPExtendStatement d) (gpApproxRel : GPApproxRelStatement d) : Codim2Inputs r d :=
  ⟨pl, ob, exists_difference_cochain r d, surgery, gpExtend, gpApproxRel⟩

/-- `Codim2Inputs` from `PLApproxStatement` and C1♭, C4′, C5 alone: `ObstructionStatement` and
`DifferenceCochainStatement` are theorems. -/
theorem Codim2Inputs.of_pl {r d : ℕ} (pl : PLApproxStatement r d) (surgery : SurgeryCone d)
    (gpExtend : GPExtendStatement d)
    (gpApproxRel : GPApproxRelStatement d) : Codim2Inputs r d :=
  Codim2Inputs.of_noDC pl (isEqCoboundary_phi_of_exists_srMap r d) surgery gpExtend gpApproxRel

/-- **Theorem 7.1** from `PLApproxStatement` and C1♭, C4′, C5 only (`theorem_7_1_cited`).

Superseded by `Final.theorem_7_1` (`Results/Final.lean`), the final form. -/
theorem theorem_7_1_pl {r N d : ℕ} (pl : PLApproxStatement r d) (surgery : SurgeryCone d)
    (gpExtend : GPExtendStatement d)
    (gpApproxRel : GPApproxRelStatement d) (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d) (h3 : ∃ i, 3 ≤ dd i)
    (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    (∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidenceEq K dd f) ↔
      ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g :=
  theorem_7_1_cited (Codim2Inputs.of_pl pl surgery gpExtend gpApproxRel) hr
    hmono hdd h3 hsum K

/-- **Theorem 1.6 (b)** from `PLApproxStatement` and C1♭, C4′, C5 only (`theorem_1_6_b_cited`).

Superseded by `Final.theorem_1_6_b` (`Results/Final.lean`), the final form. -/
theorem theorem_1_6_b_pl {r N d : ℕ} (pl : PLApproxStatement r d) (surgery : SurgeryCone d)
    (gpExtend : GPExtendStatement d)
    (gpApproxRel : GPApproxRelStatement d) (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ}
    (hmono : Monotone dd) (hdd : ∀ i, 2 ≤ dd i ∧ dd i + 2 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_1_6_b_cited (Codim2Inputs.of_pl pl surgery gpExtend gpApproxRel) hr hd
    hmono hdd hsum K

end AdmissiblePrescribable

end
