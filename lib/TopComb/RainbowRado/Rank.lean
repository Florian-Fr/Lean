module

public import TopComb.RainbowRado.Basic

/-! # Deleting columns and projecting the kernel (arXiv:1404.1537, Theorem 1.5) -/

@[expose] public section

namespace TopComb.RainbowRado
open Finset Matrix Submodule

variable {ρ ι : Type*} (A : Matrix ρ ι ℚ) (i j : ι)

/-- Column space after deleting `i` and `j`. The indices may coincide. -/
def rest : Submodule ℚ (ρ → ℚ) :=
  span ℚ (Set.range (fun a : {r // r ≠ i ∧ r ≠ j} => A.col a.val))

theorem mem_rest {r : ι} (hi : r ≠ i) (hj : r ≠ j) : A.col r ∈ rest A i j :=
  subset_span ⟨⟨r, hi, hj⟩, rfl⟩

variable [Fintype ι]

theorem col_sum (x : ι → ℚ) : A *ᵥ x = ∑ k, x k • A.col k := by
  ext r
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem rest_iff (u : ρ → ℚ) :
    u ∈ rest A i j ↔ ∃ x, A *ᵥ x = u ∧ x i = 0 ∧ x j = 0 := by
  classical
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨r, hi, hj⟩, rfl⟩ := hv
      exact ⟨Pi.single r 1, by simp, by simp [hi.symm], by simp [hj.symm]⟩
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨x, rfl, hx, hx'⟩ := hu
      obtain ⟨y, rfl, hy, hy'⟩ := hv
      exact ⟨x + y, by simp [mulVec_add, hx, hx', hy, hy']⟩
    | smul c u _ hu =>
      obtain ⟨x, rfl, hx, hx'⟩ := hu
      exact ⟨c • x, by simp [mulVec_smul, hx, hx']⟩
  · rintro ⟨x, rfl, hi, hj⟩
    rw [col_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases h : k = i
    · simp [h, hi]
    by_cases h' : k = j
    · simp [h', hj]
    exact smul_mem _ _ (mem_rest A i j h h')

/-- A projected coordinate vector can be lifted to the kernel if and only if
the corresponding column is spanned by the remaining columns. -/
theorem pivot (hij : i ≠ j) :
    A.col i ∈ rest A i j ↔ ∃ x, A *ᵥ x = 0 ∧ x i = 1 ∧ x j = 0 := by
  classical
  rw [rest_iff]
  constructor
  · rintro ⟨x, hx, hi, hj⟩
    exact ⟨Pi.single i 1 - x, by simp [mulVec_sub, hx, hi, hj, hij.symm]⟩
  · rintro ⟨x, hx, hi, hj⟩
    exact ⟨Pi.single i 1 - x, by simp [mulVec_sub, hx, hi, hj, hij.symm]⟩

variable {A}

theorem separates_iff :
    Separates A ↔ ∀ i j, i ≠ j → A.col i ∈ rest A i j := by
  constructor
  · intro h i j hij
    obtain ⟨x, y, hx, hy, hn⟩ := h i j hij
    have hne := sub_ne_zero.mpr hn
    refine (pivot A i j hij).mpr
      ⟨(x i * y j - x j * y i)⁻¹ • (y j • x - x j • y), ?_, ?_, ?_⟩
    · simp [mulVec_smul, mulVec_sub, hx, hy]
    · simp [mul_comm (y j), inv_mul_cancel₀ hne]
    · simp [mul_comm (y j)]
  · intro h i j hij
    obtain ⟨x, hx, hi, hj⟩ := (pivot A i j hij).mp (h i j hij)
    obtain ⟨y, hy, hj', hi'⟩ := (pivot A j i hij.symm).mp (h j i hij.symm)
    exact ⟨x, y, hx, hy, by simp [hi, hj, hj', hi']⟩

/-- The equivalence between the two pair conditions of Theorem 1.5, (iii) and (iv). -/
theorem stableRank_iff [Finite ρ] : StableRank A ↔ Separates A := by
  classical
  have he (i j) : rest A i j ≤ span ℚ (Set.range A.col) :=
    span_le.mpr (by rintro _ ⟨r, rfl⟩; exact subset_span ⟨r.val, rfl⟩)
  have hf (i j) : rest A j i ≤ rest A i j := by
    refine span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    exact mem_rest _ _ _ r.2.2 r.2.1
  rw [separates_iff]
  unfold StableRank
  simp only [rank_eq_finrank_span_cols]
  constructor
  · intro h i j hij
    rw [Submodule.eq_of_le_of_finrank_eq (he i j) (h i j hij)]
    exact subset_span ⟨i, rfl⟩
  · intro h i j hij
    have hle : span ℚ (Set.range A.col) ≤ rest A i j := by
      refine span_le.mpr ?_
      rintro _ ⟨r, rfl⟩
      rcases eq_or_ne r i with rfl | hi
      · exact h _ _ hij
      rcases eq_or_ne r j with rfl | hj
      · exact hf _ _ (h _ _ hij.symm)
      exact mem_rest _ _ _ hi hj
    exact congrArg (fun S : Submodule ℚ (ρ → ℚ) => Module.finrank ℚ S)
      (le_antisymm (he i j) hle)

end TopComb.RainbowRado
