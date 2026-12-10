module

public import AdmissiblePrescribable.Results.Codim2Cited
public import AdmissiblePrescribable.DiffCochain.Final
public import AdmissiblePrescribable.Obstruction.Input

@[expose] public section

/-!
# The codimension-2 inputs without `DifferenceCochainInput`

`DifferenceCochainInput` is a theorem (`differenceCochainInput`, `DiffCochain/Final.lean`). So
Lemma 5.1 needs only `PLApproxInput` (`fingerMove_of_pl`), and the bundle `Codim2Inputs` can be
built without its `dc` field (`Codim2Inputs.of_noDC`). Every `_cited` theorem of
`Results/Codim2Cited.lean` then holds without `DifferenceCochainInput`, by composing it with
`Codim2Inputs.of_noDC`.

`ObstructionInput` is a theorem too (`obstructionInput`, `Obstruction/Input.lean`). So
`Codim2Inputs.of_pl` builds the bundle from `PLApproxInput` and the PL inputs C1♭, C4′, C5 alone.
Examples: `theorem_7_1_pl` and `theorem_1_6_b_pl`.
-/

open Finset

namespace AdmissiblePrescribable

/-- **Lemma 5.1** [paper] (`FingerMove`) from PL general-position approximation alone. -/
theorem fingerMove_of_pl {r d : ℕ} (pl : PLApproxInput r d) : FingerMove r d :=
  fingerMove_of_dc_pl (differenceCochainInput r d) pl

/-- `Codim2Inputs` without the field `dc : DifferenceCochainInput r d`, which is a theorem. -/
theorem Codim2Inputs.of_noDC {r d : ℕ} (pl : PLApproxInput r d) (ob : ObstructionInput r d)
    (surgery : SurgeryCone d) (gpExtend : GPExtendInput d) (gpApproxRel : GPApproxRelInput d) : Codim2Inputs r d :=
  ⟨pl, ob, differenceCochainInput r d, surgery, gpExtend, gpApproxRel⟩

/-- `Codim2Inputs` from `PLApproxInput` and C1♭, C4′, C5 alone: `ObstructionInput` and
`DifferenceCochainInput` are theorems. -/
theorem Codim2Inputs.of_pl {r d : ℕ} (pl : PLApproxInput r d) (surgery : SurgeryCone d)
    (gpExtend : GPExtendInput d)
    (gpApproxRel : GPApproxRelInput d) : Codim2Inputs r d :=
  Codim2Inputs.of_noDC pl (obstructionInput r d) surgery gpExtend gpApproxRel

/-- **Theorem 7.1** from `PLApproxInput` and C1♭, C4′, C5 only (`theorem_7_1_cited`).

Superseded by `Final.theorem_7_1` (`Results/Final.lean`), the final form. -/
theorem theorem_7_1_pl {r N d : ℕ} (pl : PLApproxInput r d) (surgery : SurgeryCone d)
    (gpExtend : GPExtendInput d)
    (gpApproxRel : GPApproxRelInput d) (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d) (h3 : ∃ i, 3 ≤ dd i)
    (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    (∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidenceEq K dd f) ↔
      ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g :=
  theorem_7_1_cited (Codim2Inputs.of_pl pl surgery gpExtend gpApproxRel) hr
    hmono hdd h3 hsum K

/-- **Theorem 1.6 (b)** from `PLApproxInput` and C1♭, C4′, C5 only (`theorem_1_6_b_cited`).

Superseded by `Final.theorem_1_6_b` (`Results/Final.lean`), the final form. -/
theorem theorem_1_6_b_pl {r N d : ℕ} (pl : PLApproxInput r d) (surgery : SurgeryCone d)
    (gpExtend : GPExtendInput d)
    (gpApproxRel : GPApproxRelInput d) (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ}
    (hmono : Monotone dd) (hdd : ∀ i, 2 ≤ dd i ∧ dd i + 2 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_1_6_b_cited (Codim2Inputs.of_pl pl surgery gpExtend gpApproxRel) hr hd
    hmono hdd hsum K

end AdmissiblePrescribable

end
