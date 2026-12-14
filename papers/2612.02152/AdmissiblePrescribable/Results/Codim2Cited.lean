module

public import AdmissiblePrescribable.Results.Codim2
public import TopComb.PLTop.Finger
public import TopComb.PLTop.DisjProof
public import AdmissiblePrescribable.Results.MWSplit

@[expose] public section

/-!
# Codimension 2 from the inputs `Codim2Inputs`

The theorems of `Results/Codim2.lean` take the paper's own Lemma 5.1 (`FingerMove`) and
Theorem 6.1 (`GlobalDisjunction`) as hypotheses. Both follow from the inputs bundled here:
* Lemma 5.1: `fingerMove_of_dc_pl`, from `DifferenceCochainStatement` and `PLApproxStatement`;
* Theorem 6.1: `globalDisjunction_of_inputs`, from C1♭, C4′, C5 (`SurgeryCone`,
  `GPExtendStatement`, `GPApproxRelStatement`). C2♭ and C3(b) enter in the forms that occur, which
  are proved: `whitneyCone` and `exists_regNbhd_of_isConeDisk`.

`Codim2Inputs r d` bundles these inputs with `ObstructionStatement`. Every field is proved
(`exists_isGP_isStrongGP_approx`, `isEqCoboundary_phi_of_exists_srMap`, `exists_difference_cochain`,
`surgeryCone`, `exists_pl_extension_into_ball`, `exists_gpOn_approx_rel`), and
`Codim2Inputs.of_C12 (surgeryCone d)` proves the bundle. The theorems below are those of
`Results/Codim2.lean` with Lemma 5.1 and Theorem 6.1 discharged: their hypotheses are
`Codim2Inputs r d`, and `AKSStatement r` (proved: `AKS.exists_srMap_offDiag_of_not_isPrimePow`)
where `r` is not a prime power. Their final forms, without these hypotheses, are in
`Results/Final.lean`.

The same inputs give Theorem 6.1 in codimension `≥ 3` (`Codim2Inputs.globalDisjunctionStmt3`),
hence `MWInput` from `MWPosInput` (`mwInput_of_codim2Inputs`) and the paper's two codimension-3
counterexamples.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

variable {r N d : ℕ}

/-- The inputs of the codimension-2 results: PL general position (`PLApproxStatement`), tom Dieck's
obstruction theory (`ObstructionStatement`, `DifferenceCochainStatement`) and the PL inputs C1♭
(`SurgeryCone`), C4′ (`GPExtendStatement`), C5 (`GPApproxRelStatement`) of Theorem 6.1. All of them
are proved; see the module docstring. -/
structure Codim2Inputs (r d : ℕ) : Prop where
  pl : PLApproxStatement r d
  ob : ObstructionStatement r d
  dc : DifferenceCochainStatement r d
  surgery : SurgeryCone d
  gpExtend : GPExtendStatement d
  gpApproxRel : GPApproxRelStatement d

namespace Codim2Inputs

/-- [paper, Lemma 5.1] from the inputs. -/
theorem fingerMove (h : Codim2Inputs r d) : FingerMove r d :=
  fingerMove_of_dc_pl h.dc h.pl

/-- [paper, Thm. 6.1] from the inputs.

Superseded by `Final.theorem_6_1` (`Results/Final.lean`), the final form. -/
theorem globalDisjunction (h : Codim2Inputs r d) : GlobalDisjunction r d :=
  globalDisjunction_of_inputs h.surgery h.gpExtend h.gpApproxRel

/-- [paper, Thm. 6.1] in point form, from the inputs.

Superseded by `Final.theorem_6_1_stmt` (`Results/Final.lean`), the final form. -/
theorem globalDisjunctionStmt (h : Codim2Inputs r d) : GlobalDisjunctionStmt r d :=
  globalDisjunctionStmt_of_inputs h.surgery h.gpExtend h.gpApproxRel

/-- [paper, Thm. 6.1] in codimension `≥ 3`, from the inputs. -/
theorem globalDisjunctionStmt3 (h : Codim2Inputs r d) : GlobalDisjunctionStmt3 r d :=
  h.globalDisjunctionStmt.codim3

end Codim2Inputs

/-- **`MWInput`** ([paper, Thm. 4.3, ⇐]) from `MWPosInput` and the codimension-2 inputs
(`mwInput_of_parts` with `Codim2Inputs.globalDisjunctionStmt3`).

Superseded by `Final.mwInput` (`Results/Final.lean`), the final form. -/
theorem mwInput_of_codim2Inputs (h : Codim2Inputs r d) (mwp : MWPosInput r d) : MWInput r d :=
  mwInput_of_parts h.pl h.ob h.dc h.globalDisjunctionStmt3 mwp

/-- The counterexample `r = 3`, `d = 20`, `(12, 14, 14)` from the codimension-2 inputs
(`not_topAPConjecture_of_codim2_3_20`).

Superseded by `Final.not_topAPConjecture_3_20` (`Results/Final.lean`), the final form. -/
theorem not_topAPConjecture_3_20_cited (h : Codim2Inputs 3 20) : ¬ TopAPConjecture :=
  not_topAPConjecture_of_codim2_3_20 h.pl h.ob h.dc h.globalDisjunctionStmt3

/-- The counterexample `r = 6`, `d = 18`, `(15, …, 15)` from the codimension-2 inputs
(`not_topAPConjecture_of_codim2_AKS_6_18`).

Superseded by `Final.not_topAPConjecture_6_18` (`Results/Final.lean`), the final form. -/
theorem not_topAPConjecture_AKS_6_18_cited (h : Codim2Inputs 6 18) (aks : AKSStatement 6) :
    ¬ TopAPConjecture :=
  not_topAPConjecture_of_codim2_AKS_6_18 h.pl h.ob h.dc h.globalDisjunctionStmt3 aks

/-- **Theorem 7.1** from `Codim2Inputs` (`theorem_7_1`).

Superseded by `Final.theorem_7_1` (`Results/Final.lean`), the final form. -/
theorem theorem_7_1_cited (h : Codim2Inputs r d) (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d) (h3 : ∃ i, 3 ≤ dd i)
    (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    (∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidenceEq K dd f) ↔
      ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g :=
  theorem_7_1 h.pl h.ob h.fingerMove h.globalDisjunction hr hmono hdd h3 hsum K

/-- **Theorem 1.6 (b)** from `Codim2Inputs` (`theorem_1_6_b`).

Superseded by `Final.theorem_1_6_b` (`Results/Final.lean`), the final form. -/
theorem theorem_1_6_b_cited (h : Codim2Inputs r d) (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ}
    (hmono : Monotone dd) (hdd : ∀ i, 2 ≤ dd i ∧ dd i + 2 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_1_6_b h.pl h.ob h.fingerMove h.globalDisjunction hr hd hmono hdd hsum K

/-- **Theorem 7.2** from `Codim2Inputs` (`theorem_7_2`).

Superseded by `Final.theorem_7_2` (`Results/Final.lean`), the final form. -/
theorem theorem_7_2_cited (h : Codim2Inputs r d) (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d) (h3 : ∃ i, 3 ≤ dd i)
    (hsum : ∑ i, dd i = (r - 1) * d) (hunb : ¬ TopComb.Balanced dd) (K : Cx N) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_7_2 h.pl h.ob h.fingerMove h.globalDisjunction hr hmono hdd h3 hsum hunb K

/-- [paper, remark after Thm. 7.2] from `Codim2Inputs` and `AKSStatement`
(`theorem_7_2_of_not_isPrimePow`).

Superseded by `Final.theorem_7_2_of_not_isPrimePow` (`Results/Final.lean`), the final form. -/
theorem theorem_7_2_of_not_isPrimePow_cited (h : Codim2Inputs r d) (aks : AKSStatement r)
    (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r) {dd : Fin r → ℕ} (hmono : Monotone dd)
    (hdd : ∀ i, dd i + 2 ≤ d) (h3 : ∃ i, 3 ≤ dd i) (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_7_2_of_not_isPrimePow h.pl h.ob h.fingerMove h.globalDisjunction aks hr hnpp hmono hdd
    h3 hsum K

/-- **Theorem 1.4 (b)** from `Codim2Inputs` (`theorem_1_4_b`).

Superseded by `Final.theorem_1_4_b` (`Results/Final.lean`), the final form. -/
theorem theorem_1_4_b_cited (h : Codim2Inputs r d) (aks : AKSStatement r) (hr : 2 ≤ r) (hd : 5 ≤ d)
    {dd : Fin r → ℕ} (hadm : Admissible r d dd) (hrange : ∀ i, dd i + 2 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hnot : ¬ IsPrimePow r ∨ ¬ Admissible r d (dhat dd)) :
    ¬ TopPrescribable r d dd :=
  theorem_1_4_b h.pl h.ob h.fingerMove h.globalDisjunction aks hr hd hadm hrange hsum hnot

/-- **Theorem 1.2 (ii.b)** from `Codim2Inputs` (`theorem_1_2_ii_b`).

Superseded by `Final.theorem_1_2_ii_b` (`Results/Final.lean`), the final form. -/
theorem theorem_1_2_ii_b_cited (h : Codim2Inputs r d) (aks : AKSStatement r) (hr : 2 ≤ r)
    {dd : Fin r → ℕ} (hadm : Admissible r d dd) (hrange : ∀ i, 2 ≤ dd i ∧ dd i + 2 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hnot : ¬ Admissible r d (dhat dd) ∨ ¬ IsPrimePow r) :
    ¬ TopPrescribable r d dd :=
  theorem_1_2_ii_b h.pl h.ob h.fingerMove h.globalDisjunction aks hr hadm hrange hsum hnot

/-- Conjecture 1.1 fails for `r = 3`, `d = 8`, `(4, 6, 6)`, from `Codim2Inputs`
(`not_topAPConjecture_of_codim2_3_8`).

Superseded by `Final.not_topAPConjecture_3_8` (`Results/Final.lean`), the final form. -/
theorem not_topAPConjecture_of_codim2_3_8_cited (h : Codim2Inputs 3 8) : ¬ TopAPConjecture :=
  not_topAPConjecture_of_codim2_3_8 h.pl h.ob h.fingerMove h.globalDisjunction

end AdmissiblePrescribable

end
