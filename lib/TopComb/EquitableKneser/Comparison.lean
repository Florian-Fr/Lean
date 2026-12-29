module

public import TopComb.EquitableKneser.Chromatic
public import TopComb.Kneser.ColorabilityDefect

/-! # Comparison with the colorability defects of Ziegler and Dol'nikov–Kříž -/

@[expose] public section

namespace TopComb.EquitableKneser

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α] {F : Set (Finset α)} {r : ℕ}

/-- The s-disjoint colorability defect without the equitable size condition. -/
noncomputable def plainDefect (r : ℕ) (s : α → ℕ) (F : Set (Finset α)) : ℕ := by
  classical
  exact (∑ x, s x) - (univ.filter fun A : Fin r → Finset α =>
    Admissible s A ∧ ∀ i, ∀ E ∈ F, ¬ E ⊆ A i).sup fun A => ∑ i, #(A i)

theorem plainDefect_le (r : ℕ) (s : α → ℕ) (F : Set (Finset α)) :
    plainDefect r s F ≤ defect r s F := by
  classical
  unfold plainDefect defect covered
  apply Nat.sub_le_sub_left
  apply sup_mono
  intro A h
  have ha := (mem_filter.mp h).2
  exact mem_filter.mpr ⟨mem_univ _,ha.1,ha.2.2⟩

theorem plainDefect_one (r : ℕ) (F : Set (Finset α)) :
    plainDefect r (fun _ => 1) F = colorabilityDefect r F := by
  classical
  unfold plainDefect colorabilityDefect colorabilityDefectOn maxAvoidingCardOn AvoidingTupleOn
  simp [admissible_one]

theorem colorabilityDefect_le_equitable (r : ℕ) (F : Set (Finset α)) :
    colorabilityDefect r F ≤ equitableDefect r F := by
  rw [← plainDefect_one, ← defect_one]
  exact plainDefect_le _ _ _

/-- Ziegler's ceiling bound is at most the equitable ceiling bound. -/
theorem compare_bounds (hr : 2 ≤ r) (s : α → ℕ) (F : Set (Finset α)) :
    plainDefect r s F ⌈/⌉ (r-1) ≤ defect r s F ⌈/⌉ (r-1) := by
  apply (ceilDiv_le_iff_le_mul (by omega)).mpr
  exact (plainDefect_le _ _ _).trans ((ceilDiv_le_iff_le_mul (by omega)).mp le_rfl)

end TopComb.EquitableKneser
