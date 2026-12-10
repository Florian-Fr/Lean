module

public import AdmissiblePrescribable.AKS.Assembly

@[expose] public section

/-!
# `AKSInput 6` from an explicit identity

`1 - C(6,1) - C(6,2) + C(6,3) = 1 - 6 - 15 + 20 = 0`: three orbits, pushed with signs `-, -, +`.
This case needs no Lucas argument; `aksInput` (`General.lean`) covers every `r`.
-/

noncomputable section

namespace AdmissiblePrescribable.AKS

/-- **(AKS₆)**, proved. -/
theorem aksInput_six : AKSInput 6 := by
  intro hr _ U _ _ K h1 h2 h3 h4
  refine aks_of_steps hr (S := Fin 3) ![1, 2, 3] (fun j => Real.pi * ((j : ℝ) + 1) / 4)
    ![false, false, true] ?_ ?_ ?_ ?_ U K h1 h2 h3 h4
  · intro s; fin_cases s <;> simp
  · intro s
    have h0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
    have h2 : (s : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ s.2
    constructor
    · positivity
    · rw [div_lt_iff₀ (by norm_num)]
      nlinarith [Real.pi_pos]
  · intro a b h
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have : ((a : ℕ) : ℝ) = (b : ℕ) := by
      field_simp at h
      linarith
    exact Fin.ext (by exact_mod_cast this)
  · simp [Fin.sum_univ_three, Nat.choose]

end AdmissiblePrescribable.AKS
