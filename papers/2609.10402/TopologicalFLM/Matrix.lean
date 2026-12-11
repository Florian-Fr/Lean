module

public import TopologicalFLM.Main

@[expose] public section

/-!
# Theorem 12 in the original signed coordinates

The finite maximum condition is written as the existence of a witnessing row.
Doubling the index types avoids choosing an enumeration for the signed blocks.
-/

noncomputable section
open Finset Set
namespace TopologicalFLM
open TopComb
variable {I J : Type*} [Fintype I] [Fintype J]

def matrixRegion (B : I → J → ℝ) (ρ : ℝ) : Set (J → ℝ) :=
  {x | (∑ j, |x j|) = 1 ∧ ∃ i, ρ ≤ |row B x i|}

omit [Fintype I] in
theorem row_neg_input (B : I → J → ℝ) (x : J → ℝ) (i : I) : row B (-x) i = -row B x i := by
  simp [row]

def matrixNeg (B : I → J → ℝ) (ρ : ℝ) : matrixRegion B ρ → matrixRegion B ρ :=
  fun x => ⟨-x.val, by simpa [matrixRegion, row_neg_input] using x.property⟩

def doubled (B : I → J → ℝ) (hB : ∀ i j, |B i j| ≤ 1) : PairedMatrix (I ⊕ I) (J ⊕ J) where
  B := Sum.elim (fun i => Sum.elim (B i) (fun j => -B i j))
    (fun i => Sum.elim (fun j => -B i j) (B i))
  r := Equiv.sumComm _ _
  s := Equiv.sumComm _ _
  rr := by rintro (i|i) <;> rfl
  ss := by rintro (j|j) <;> rfl
  neg_row := by rintro (i|i) (j|j) <;> simp
  neg_col := by rintro (i|i) (j|j) <;> simp
  bound := by rintro (i|i) (j|j) <;> simp [hB]

def splitSigns (x : J → ℝ) : J ⊕ J → ℝ :=
  Sum.elim (fun j => max (x j) 0) (fun j => max (-x j) 0)

omit [Fintype I] in
theorem split_row (B : I → J → ℝ) (hB : ∀ i j, |B i j| ≤ 1) (x : J → ℝ) (i : I) :
    row (doubled B hB).B (splitSigns x) (.inl i) = row B x i := by
  unfold row
  rw [Fintype.sum_sum_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  change B i j * max (x j) 0 + -B i j * max (-x j) 0 = _
  rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, max_zero_sub_max_neg_zero_eq_self]

omit [Fintype I] in
theorem split_mem {B : I → J → ℝ} (hB : ∀ i j, |B i j| ≤ 1) {ρ : ℝ}
    {x : J → ℝ} (hx : x ∈ matrixRegion B ρ) : splitSigns x ∈ (doubled B hB).region ρ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (j|j) <;> exact le_max_right _ _
  · rw [Fintype.sum_sum_type, ← sum_add_distrib]
    simpa [splitSigns, max_zero_add_max_neg_zero_eq_abs_self] using hx.1
  · obtain ⟨i, hi⟩ := hx.2
    rw [← split_row B hB] at hi
    rcases le_abs.mp hi with h | h
    · exact ⟨.inl i, h⟩
    · exact ⟨(doubled B hB).r (.inl i), by rw [PairedMatrix.row_neg]; exact h⟩

theorem matrix_log_bound [Nonempty I] [Nonempty J] (B : I → J → ℝ) (hB : ∀ i j, |B i j| ≤ 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    IndexLE (matrixNeg B ρ) (targetDim (2 * Fintype.card I) (2 * Fintype.card J) ρ) := by
  have hc : Continuous (splitSigns (J := J)) := by
    apply continuous_pi
    rintro (j|j) <;> simp only [splitSigns, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  let f : C(matrixRegion B ρ, (doubled B hB).region ρ) :=
    ⟨fun x => ⟨splitSigns x.val, split_mem hB x.property⟩, (hc.comp continuous_subtype_val).subtype_mk _⟩
  have he (x) : f (matrixNeg B ρ x) = (doubled B hB).swap ρ (f x) := by
    apply Subtype.ext
    change splitSigns (-x.val) = splitSigns x.val ∘ (Equiv.sumComm J J)
    funext j
    cases j <;> simp [splitSigns]
  have h := simplexEstimate inferInstance inferInstance (doubled B hB) ρ hρ hρ'
  simpa only [Fintype.card_sum, two_mul] using h.pullback f he

private theorem index_min {X : Type*} [TopologicalSpace X] {τ : X → X} {m n : ℕ}
    (hm : IndexLE τ m) (hn : IndexLE τ n) : IndexLE τ (min m n) := by
  rcases le_total m n with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-- Theorem 12. The region may be empty, in which case the witness is vacuous. -/
theorem matrixBound {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (B : Fin m → Fin n → ℝ)
    (hB : ∀ i j, |B i j| ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    IndexLE (matrixNeg B ρ) (min (m-1) (min (n-1) (targetDim (2*m) (2*n) ρ))) := by
  cases m with | zero => contradiction | succ m => ?_
  cases n with | zero => contradiction | succ n => ?_
  apply index_min
  · apply indexLE_of_coordinates (d := m) (fun i (x : matrixRegion B ρ) => row B x.val i)
    · intro i
      exact (show Continuous (fun x => row B x i) by unfold row; fun_prop).comp continuous_subtype_val
    · exact fun i x => row_neg_input B x.val i
    · intro x
      obtain ⟨i,hi⟩ := x.property.2
      exact ⟨i, abs_pos.mp (hρ.trans_le hi)⟩
  apply index_min
  · apply indexLE_of_coordinates (d := n) (fun j (x : matrixRegion B ρ) => x.val j)
    · exact fun j => (continuous_apply j).comp continuous_subtype_val
    · exact fun _ _ => rfl
    · intro x
      by_contra! he
      have h := x.property.1
      simp [he] at h
  simpa only [Fintype.card_fin] using matrix_log_bound B hB hρ hρ'

end TopologicalFLM
