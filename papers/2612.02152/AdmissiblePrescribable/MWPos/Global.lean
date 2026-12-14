module

public import TopComb.MW.Main.Global
public import AdmissiblePrescribable.MWPos.Results
public import AdmissiblePrescribable.Results.Codim3
public import TopComb.AKS.General

@[expose] public section

/-!
# Endpoints of 2612.02152 from the interface statements of the globalization

The general part, `MWPosInput r d` and `MWInput r d` from the interface statements
(`TopComb.MW.LocalInputs`), is `TopComb.MW.Main.Global` in the library. This file applies it to
the codimension-3 results of 2612.02152 (`Results/Codim3.lean`, through
`AdmissiblePrescribable.MWPos.Results`):
* first routing, under `MWCodim3 r d` (`TopComb.MW.mwInput_of_local`): Theorems 4.3, 1.6 (a), 4.2,
  1.4 (a), 1.2 (ii.a) (`theorem_*_of_local`);
* second routing, through 2612.02152's own split with its last cited input C1 (`SurgeryCone`):
  `mwInput_of_local_C` and Theorem 4.3 (`theorem_4_3_of_local_C`). The other codimension-3
  results by this routing are in `AdmissiblePrescribable.MWPos.GlobalEndpoints`.

Every use of `Results/` goes through `AdmissiblePrescribable.MWPos.Results`.
-/

namespace AdmissiblePrescribable.MWPos

open Set Metric TopComb TopComb.MW
open Finset (card)

variable {r d : ℕ}

/-! ### Endpoints of 2612.02152, first routing (`mwInput_of_local`, codimension `≥ 3`) -/

/-- [paper, Thm 4.3] from the interfaces. -/
theorem theorem_4_3_of_local {Reg : FamilyClass r d} (h : LocalInputs r d Reg)
    (hc : MWCodim3 r d) (hr : 2 ≤ r) (hd : 2 ≤ d) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) {N : ℕ} (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  Results.theorem_4_3 (mwInput_of_local h hc) hr hd hdd K

/-- [paper, Thm 1.6 (a)] from the interfaces. -/
theorem theorem_1_6_a_of_local {Reg : FamilyClass r d} (h : LocalInputs r d Reg)
    (hc : MWCodim3 r d) (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) {N : ℕ} (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_1_6_a (mwInput_of_local h hc) hr hd hdd K

/-- [paper, Thm 4.2] from the interfaces. -/
theorem theorem_4_2_of_local {Reg : FamilyClass r d} (h : LocalInputs r d Reg)
    (hc : MWCodim3 r d) (hr : 2 ≤ r) (hd : 2 ≤ d) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (hhat : ∑ i, dhat dd i < (r - 1) * d)
    (N : ℕ) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ → ¬ ImagesMeet f σ :=
  theorem_4_2 (mwInput_of_local h hc) hr hd hdd hhat N

/-- [paper, Thm 1.4 (a)] from the interfaces. -/
theorem theorem_1_4_a_of_local {Reg : FamilyClass r d} (h : LocalInputs r d Reg)
    (hc : MWCodim3 r d) (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ} (hadm : Admissible r d dd)
    (hrange : ∀ i, (r + 1) * dd i + 3 ≤ r * d) (hh : ¬ IsPrimePow r ∨ ¬ Admissible r d (dhat dd)) :
    ¬ TopPrescribable r d dd :=
  theorem_1_4_a (mwInput_of_local h hc) (AKS.exists_srMap_offDiag_of_not_isPrimePow r) hr hd hadm
    hrange hh

/-- [paper, Thm 1.2 (ii.a)] from the interfaces. -/
theorem theorem_1_2_ii_a_of_local {Reg : FamilyClass r d} (h : LocalInputs r d Reg)
    (hc : MWCodim3 r d) (hr : 2 ≤ r) {dd : Fin r → ℕ} (hadm : Admissible r d dd)
    (hrange : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d)
    (hh : ¬ Admissible r d (dhat dd) ∨ ¬ IsPrimePow r) : ¬ TopPrescribable r d dd :=
  theorem_1_2_ii_a (mwInput_of_local h hc) (AKS.exists_srMap_offDiag_of_not_isPrimePow r) hr hadm
    hrange hh

/-! ### Second routing: 2612.02152's split with C1 -/

/-- `MWInput` through 2612.02152's split, from its last cited input C1 and the interfaces. -/
theorem mwInput_of_local_C {Reg : FamilyClass r d} (h : LocalInputs r d Reg)
    (surgery : SurgeryCone d) : MWInput r d :=
  Results.mwInput_of_codim2Inputs (Results.codim2Inputs_of_surgery surgery) (mwPosInput_of_local h)

/-- [2612.02152, Thm 4.3] from C1 and the interfaces. -/
theorem theorem_4_3_of_local_C {Reg : FamilyClass r d} (h : LocalInputs r d Reg)
    (surgery : SurgeryCone d) (hr : 2 ≤ r) (hd : 2 ≤ d) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) {N : ℕ} (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  Results.theorem_4_3 (mwInput_of_local_C h surgery) hr hd hdd K

end AdmissiblePrescribable.MWPos
