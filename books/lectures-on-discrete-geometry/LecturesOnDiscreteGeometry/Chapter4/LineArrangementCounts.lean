module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Arrangement.FaceCounts.SimpleArrangements

/-!
# Chapter 4: Arrangements of lines in general position

J. Matoušek, *Lectures on Discrete Geometry*, Section 4.1, p. 43.

The lines are the zero sets of affine forms `f_i` on the plane that are not constant. They are in
general position if any two of them meet in exactly one point and no three have a common point. The
set `faces f` consists of the sign vectors of the faces, and `faceDim f σ` is the dimension of a
face; the vertices, edges and cells are the faces of dimension `0`, `1` and `2`.
-/

public section

open Finset Module TopComb.AffineArrangement

namespace LecturesOnDiscreteGeometry

variable {n : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}

private theorem isGeneralPosition_of_lines (h1 : ∀ i, (f i).linear ≠ 0)
    (h2 : ∀ i j, i ≠ j → ∃ v, {x | f i x = 0} ∩ {x | f j x = 0} = {v})
    (h3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x, ¬(f i x = 0 ∧ f j x = 0 ∧ f k x = 0)) :
    IsGeneralPosition f := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  rcases lt_or_ge n 2 with hn | hn
  · have hc : ∀ t : Finset (Fin n), #t ≤ 1 := fun t =>
      (card_le_univ t).trans (by rw [Fintype.card_fin]; omega)
    refine isGeneralPosition_iff.2 ⟨fun t _ => ?_, fun t ht => ?_⟩
    · rcases t.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · rw [coe_empty]
        exact linearIndepOn_empty ℝ _
      · have h4 : t = {i} := eq_singleton_iff_unique_mem.2
          ⟨hi, fun j hj => card_le_one.1 (hc t) j hj i hi⟩
        rw [h4, coe_singleton]
        exact LinearIndepOn.singleton (h1 i)
    · have := hc t
      omega
  · refine (isGeneralPosition_iff_of_card (by rw [hd, Fintype.card_fin]; exact hn)).2
      ⟨fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 (ht.trans hd)
      obtain ⟨v, hv⟩ := h2 i j hij
      refine ⟨v, hv ▸ Set.ext fun x => ?_⟩
      simp
    · rw [hd] at ht
      obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := card_eq_three.1 ht
      refine Set.eq_empty_of_forall_notMem fun x hx => h3 i j k hij hik hjk x ?_
      have h4 := (mem_flat.1 hx).2
      exact ⟨h4 i (by simp), h4 j (by simp), h4 k (by simp)⟩

/-- **The numbers of vertices, edges and cells** (p. 43). An arrangement of `n` lines in general
position in the plane has `C(n, 2)` vertices, `n^2` edges and `C(n, 2) + n + 1` cells. -/
theorem page_43_general_position (h1 : ∀ i, (f i).linear ≠ 0)
    (h2 : ∀ i j, i ≠ j → ∃ v, {x | f i x = 0} ∩ {x | f j x = 0} = {v})
    (h3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x, ¬(f i x = 0 ∧ f j x = 0 ∧ f k x = 0)) :
    {σ ∈ faces f | faceDim f σ = 0}.ncard = n.choose 2 ∧
      {σ ∈ faces f | faceDim f σ = 1}.ncard = n ^ 2 ∧
      {σ ∈ faces f | faceDim f σ = 2}.ncard = n.choose 2 + n + 1 := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hf := isGeneralPosition_of_lines h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [hf.ncard_vertices, hd, Fintype.card_fin]
  · rw [hf.ncard_faces_dim (by rw [hd]; omega), hd, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp only [sum_range_succ, range_zero, sum_empty, Nat.choose_zero_right, Nat.choose_one_right]
      rw [show 0 + 1 + (n - (2 - 1)) = n by omega, pow_two, Nat.choose_one_right]
  · rw [hf.ncard_faces_dim (by rw [hd]), hd, Fintype.card_fin]
    simp only [sum_range_succ, range_zero, sum_empty, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.sub_self, Nat.sub_zero]
    ring

end LecturesOnDiscreteGeometry
