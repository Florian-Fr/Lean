module

public import TopComb.QuantitativeDBS.Necessary

/-! # The sharp infeasibility bound -/

@[expose] public section
noncomputable section
namespace TopComb.QuantitativeDBS
open Finset
open scoped Classical

open AlgebraicHelly
variable {n k h : ℕ} {I : Type}

private def corner (s : Finset (Fin n)) : Row n :=
  ∑ i : Fin n, if i ∈ s then coord i - fixed 1 else -coord i

private theorem corner_apply (s : Finset (Fin n)) (x : Fin n → ℝ) :
    corner s x = ∑ i, if i ∈ s then (x i - 1) else -x i := by
  rw [corner,sum_rows]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s <;> simp [h,coord,fixed]

private theorem corner_strict (s t : Finset (Fin n)) (hne : t ≠ s) : corner t (flag s) < 0 := by
  rw [corner_apply]
  have h : ∀ i ∈ univ, (if i ∈ t then flag s i - 1 else -flag s i) ≤ 0 := by
    intro i _
    split
    · exact sub_nonpos.mpr (flag_bounds s i).2
    exact neg_nonpos.mpr (flag_bounds s i).1
  refine lt_of_le_of_ne (sum_nonpos h) fun he => hne ?_
  ext i
  have hz := (sum_eq_zero_iff_of_nonpos h).mp he i (mem_univ i)
  by_cases h₁ : i ∈ t <;> by_cases h₂ : i ∈ s <;> simp_all [flag]

/-- The abstract of arXiv:1405.2480, sharpness for infeasible systems. -/
theorem no_points (n : ℕ) : number n 0 = 2^n := by
  refine le_antisymm ((number_le n 0).trans ?_) ?_
  · simp [limit]
  have he : points {x | ∀ s : Finset (Fin n), corner s x < 0} =
      ((∅ : Finset (Fin n → ℝ)) : Set _) := by
    simp only [coe_empty,Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨z,rfl⟩,h⟩
    let s := univ.filter fun i => 0 < z i
    apply (h s).not_ge
    rw [corner_apply]
    refine sum_nonneg fun i _ => ?_
    simp only [s,mem_filter,mem_univ,true_and,grid]
    split
    · rw [sub_nonneg]
      exact_mod_cast (show (1 : ℤ) ≤ z i from by omega)
    · rw [neg_nonneg]
      exact_mod_cast (show z i ≤ 0 from by omega)
  simpa using necessary corner ∅ rfl he flag
    (fun s => ⟨flag_mem s,notMem_empty _⟩) corner_strict

end TopComb.QuantitativeDBS
