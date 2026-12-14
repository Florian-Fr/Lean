module

public import TopComb.MW.Main.Global
public import AdmissiblePrescribable.MWPos.Global

@[expose] public section

/-!
# The codimension-3 endpoints of 2612.02152 from the local interfaces and C1

`AdmissiblePrescribable.MWPos.mwInput_of_local_C` (`TopComb.MW.Main.Global`) gives `MWInput r d` for every `r` from the
interfaces of the globalization (`LocalInputs r d Reg`) and 2612.02152's last cited PL input C1
(`SurgeryCone d`). This file applies it to the remaining codimension-3 results of 2612.02152
(`Results/Codim3.lean`, through `AdmissiblePrescribable.MWPos.Results`): Theorems 1.6 (a), 4.2, 1.4 (a) and
1.2 (ii.a). `AKSStatement` is discharged by `AKS.exists_srMap_offDiag_of_not_isPrimePow` (proved in
2612.02152). Theorem 4.3 is `AdmissiblePrescribable.MWPos.theorem_4_3_of_local_C`.
-/

namespace AdmissiblePrescribable.MWPos
open TopComb TopComb.MW

open TopComb AdmissiblePrescribable

variable {r d : ℕ}

/-- [2612.02152, Thm 1.6 (a)] from C1 and the interfaces. -/
theorem theorem_1_6_a_of_local_C {Reg : FamilyClass r d} (h : LocalInputs r d Reg)
    (surgery : SurgeryCone d) (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) {N : ℕ} (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  Results.theorem_1_6_a (mwInput_of_local_C h surgery) hr hd hdd K

/-- [2612.02152, Thm 4.2] from C1 and the interfaces. -/
theorem theorem_4_2_of_local_C {Reg : FamilyClass r d} (h : LocalInputs r d Reg)
    (surgery : SurgeryCone d) (hr : 2 ≤ r) (hd : 2 ≤ d) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (hhat : ∑ i, dhat dd i < (r - 1) * d)
    (N : ℕ) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ → ¬ ImagesMeet f σ :=
  Results.theorem_4_2 (mwInput_of_local_C h surgery) hr hd hdd hhat N

/-- [2612.02152, Thm 1.4 (a)] from C1 and the interfaces (`AKSStatement` proved). -/
theorem theorem_1_4_a_of_local_C {Reg : FamilyClass r d} (h : LocalInputs r d Reg)
    (surgery : SurgeryCone d) (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ}
    (hadm : Admissible r d dd) (hrange : ∀ i, (r + 1) * dd i + 3 ≤ r * d)
    (hnot : ¬ IsPrimePow r ∨ ¬ Admissible r d (dhat dd)) :
    ¬ TopPrescribable r d dd :=
  Results.theorem_1_4_a (mwInput_of_local_C h surgery)
    (AKS.exists_srMap_offDiag_of_not_isPrimePow r) hr hd hadm hrange hnot

/-- [2612.02152, Thm 1.2 (ii.a)] from C1 and the interfaces (`AKSStatement` proved). -/
theorem theorem_1_2_ii_a_of_local_C {Reg : FamilyClass r d} (h : LocalInputs r d Reg)
    (surgery : SurgeryCone d) (hr : 2 ≤ r) {dd : Fin r → ℕ} (hadm : Admissible r d dd)
    (hrange : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d)
    (hnot : ¬ Admissible r d (dhat dd) ∨ ¬ IsPrimePow r) :
    ¬ TopPrescribable r d dd :=
  Results.theorem_1_2_ii_a (mwInput_of_local_C h surgery)
    (AKS.exists_srMap_offDiag_of_not_isPrimePow r) hr hadm hrange hnot

end AdmissiblePrescribable.MWPos
