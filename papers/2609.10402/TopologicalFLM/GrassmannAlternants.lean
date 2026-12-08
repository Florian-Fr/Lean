module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

/-! A coefficient of a power of the first power sum times a Vandermonde
determinant. Multiplication by the power sum raises one exponent. Starting
with strictly decreasing exponents, every surviving move has positive sign. -/

@[expose] public section
noncomputable section

namespace TopologicalFLM.Geometry.Borel
open Finset MvPolynomial TauCeti

private abbrev weight {n : ℕ} (α : Fin n → ℕ) := Finsupp.equivFunOnFinite.symm α

private def walkCoeff {n : ℕ} (α β : Fin n → ℕ) (m : ℕ) : ℚ :=
  (psum (Fin n) ℚ 1 ^ m * alternant (Fin n) ℚ α).coeff (weight β)

private theorem walk_zero {n : ℕ} {α β : Fin n → ℕ} (hα : StrictAnti α) (hβ : StrictAnti β) :
    walkCoeff α β 0 = if α = β then 1 else 0 := by
  classical
  simp only [walkCoeff, pow_zero, one_mul]
  split_ifs with he
  · subst β
    simpa [weight] using coeff_alternant_of_injective (R := ℚ) hα.injective (1 : Equiv.Perm (Fin n))
  · rw [coeff_alternant]
    apply sum_eq_zero
    intro τ hτ
    have h : β ∘ τ = α := by simpa [weight] using (mem_filter.mp hτ).2
    have hm : StrictMono (τ : Fin n → Fin n) := by
      intro i j hij
      apply hβ.lt_iff_gt.mp
      simpa only [← h, Function.comp_apply] using hα hij
    exact (he (by rw [← h, hm.eq_id]; rfl)).elim

private theorem walk_step {n : ℕ} (α β : Fin n → ℕ) (m : ℕ) :
    walkCoeff α β (m+1) =
      ∑ j ∈ univ.filter (fun j => ∀ i, α i ≠ α j + 1),
        walkCoeff (Function.update α j (α j + 1)) β m := by
  classical
  simp only [walkCoeff, pow_succ, mul_assoc, psum_mul_alternant_eq_sum_filter (by decide : 0 < 1),
    mul_sum, coeff_sum]

private theorem raised_strictAnti {n : ℕ} {α : Fin n → ℕ} (hα : StrictAnti α)
    {k : Fin n} (hk : ∀ i, α i ≠ α k + 1) : StrictAnti (Function.update α k (α k + 1)) := by
  intro i j hij
  have h := hα hij
  by_cases hi : i = k
  · subst i
    simpa only [Function.update_self, Function.update_of_ne (ne_of_gt hij)] using
      h.trans (Nat.lt_succ_self _)
  · rw [Function.update_of_ne hi]
    by_cases hj : j = k
    · subst j
      rw [Function.update_self]
      have := hk i
      omega
    · simpa only [Function.update_of_ne hj] using h

private theorem walk_nonneg {n : ℕ} {α β : Fin n → ℕ} (hα : StrictAnti α) (hβ : StrictAnti β)
    (m : ℕ) : 0 ≤ walkCoeff α β m := by
  classical
  induction m generalizing α with
  | zero => rw [walk_zero hα hβ]; split <;> norm_num
  | succ m ih =>
    rw [walk_step]
    exact sum_nonneg fun _ hj => ih (raised_strictAnti hα (mem_filter.mp hj).2)

private theorem walk_pos {n : ℕ} {α β : Fin n → ℕ} (hα : StrictAnti α) (hβ : StrictAnti β)
    (hle : ∀ i, α i ≤ β i) (m : ℕ) (hm : ∑ i, (β i - α i) = m) :
    0 < walkCoeff α β m := by
  classical
  induction m generalizing α with
  | zero =>
    have he : α = β := by
      funext i
      have hi := single_le_sum (f := fun j => β j - α j) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have := hle i
      omega
    rw [walk_zero hα hβ]
    simp [he]
  | succ m ih =>
    let s := univ.filter fun i => α i < β i
    have hs : s.Nonempty := by
      by_contra! hempty
      have heq (i) : α i = β i := (hle i).antisymm (le_of_not_gt fun h =>
        Finset.notMem_empty i (hempty ▸ (mem_filter.mpr ⟨mem_univ i,h⟩ : i ∈ s)))
      simp [heq] at hm
    let j := s.min' hs
    have hj : α j < β j := (mem_filter.mp (min'_mem s hs)).2
    have hfree (i) : α i ≠ α j + 1 := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hn : i ∉ s := fun hi => (not_le.mpr hij) (min'_le s i hi)
        have he : β i ≤ α i := le_of_not_gt fun h => hn (mem_filter.mpr ⟨mem_univ _, h⟩)
        have := hβ hij
        omega
      · omega
      · have := hα hji
        omega
    let γ := Function.update α j (α j + 1)
    have hle' (i) : γ i ≤ β i := by
      by_cases hi : i = j
      · subst i; simpa [γ] using hj
      · simpa [γ, Function.update_of_ne hi] using hle i
    have hsum : ∑ i, (β i - γ i) = m := by
      rw [← add_sum_erase _ _ (mem_univ j)] at hm ⊢
      have he : ∑ i ∈ univ.erase j, (β i - γ i) = ∑ i ∈ univ.erase j, (β i - α i) :=
        sum_congr rfl fun i hi => by simp [γ, Function.update_of_ne (mem_erase.mp hi).1]
      rw [he]
      simp only [γ, Function.update_self]
      omega
    rw [walk_step]
    exact sum_pos' (fun _ hi => walk_nonneg (raised_strictAnti hα (mem_filter.mp hi).2) hβ m)
      ⟨j, mem_filter.mpr ⟨mem_univ _, hfree⟩, ih (raised_strictAnti hα hfree) hle' hsum⟩

/-- The rectangle obtained by adding `a` to each of the `b` staircase exponents
occurs with positive coefficient after `a*b` unit moves. -/
theorem rectangle_coeff_pos (a b : ℕ) :
    0 < (psum (Fin b) ℚ 1 ^ (a*b) * alternant (Fin b) ℚ (fun i => b-1-i)).coeff
      (Finsupp.equivFunOnFinite.symm fun i : Fin b => b-1-i+a) := by
  have hδ : StrictAnti (fun i : Fin b => b-1-i.val) := by
    intro i j hij
    have := i.isLt
    have := j.isLt
    change i.val < j.val at hij
    dsimp
    omega
  apply walk_pos hδ (fun _ _ h => Nat.add_lt_add_right (hδ h) a) (fun _ => Nat.le_add_right _ _)
  simp [Nat.mul_comm]

end TopologicalFLM.Geometry.Borel
