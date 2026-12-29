module

public import TopComb.SkeletonConnectivity.Basic

/-! # Face counts in intervals of the face lattice -/

@[expose] public section

namespace TopComb.SkeletonConnectivity
open Set Convex Polytopes

/-- Counting incidence pairs by either projection. -/
theorem double_count {α β : Type*} {A : Set α} {B : Set β} (ha : A.Finite) (hb : B.Finite)
    (R : α → β → Prop) {a b : ℕ}
    (hl : ∀ x ∈ A, a ≤ {y ∈ B | R x y}.ncard)
    (hu : ∀ y ∈ B, {x ∈ A | R x y}.ncard ≤ b) : A.ncard * a ≤ B.ncard * b := by
  classical
  have he (x) : (hb.toFinset.filter (R x)).card = {y ∈ B | R x y}.ncard := by
    rw [← ncard_coe_finset]
    congr 1
    ext
    simp
  have he' (y) : (ha.toFinset.filter (fun x => R x y)).card = {x ∈ A | R x y}.ncard := by
    rw [← ncard_coe_finset]
    congr 1
    ext
    simp
  calc
    _ = ∑ _x ∈ ha.toFinset, a := by rw [ncard_eq_toFinset_card A ha]; simp
    _ ≤ ∑ x ∈ ha.toFinset, (hb.toFinset.filter (R x)).card :=
      Finset.sum_le_sum fun x hx => (hl x (ha.mem_toFinset.mp hx)).trans_eq (he x).symm
    _ = ∑ y ∈ hb.toFinset, (ha.toFinset.filter (fun x => R x y)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ _y ∈ hb.toFinset, b :=
      Finset.sum_le_sum fun y hy => (he' y).trans_le (hu y (hb.mem_toFinset.mp hy))
    _ = _ := by rw [ncard_eq_toFinset_card B hb]; simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P A B F H J : Set E} {r : ℕ}

/-- The face figure, including the trivial lower endpoint of rank zero. -/
theorem interval (hP : IsPolytope P) (hF : IsFace P F) :
    ∃ Q : Set E, IsPolytope Q ∧ faceRank F + faceRank Q = faceRank P ∧ ∀ r,
      (above P F r).ncard = {B | IsFace Q B ∧ faceRank F + faceRank B = r}.ncard := by
  rcases F.eq_empty_or_nonempty with rfl | hn
  · exact ⟨P, hP, by simp, fun r => by simp [above_empty, layer]⟩
  obtain ⟨Q, hQ⟩ := exists_isFaceFigure hP hF hn
  refine ⟨Q, hQ.isPolytope hP, hQ.faceRank_add hP, fun r => ?_⟩
  rw [hQ.ncard_faces hP (· = r)]
  congr 1
  ext
  simp [above, layer, and_left_comm, and_comm]

theorem covers (hP : IsPolytope P) (hF : IsFace P F) :
    faceRank P - faceRank F ≤ (above P F (faceRank F + 1)).ncard := by
  obtain ⟨Q, hQ, h, he⟩ := interval hP hF
  rw [he, show faceRank P - faceRank F = faceRank Q by omega]
  simp only [Nat.add_left_cancel_iff]
  rw [← ncard_extremePoints_eq hQ]
  exact faceRank_le_ncard_extremePoints hQ

theorem facets (hP : IsPolytope P) (hF : IsFace P F) (hr : faceRank P = r+1) :
    faceRank P - faceRank F ≤ (above P F r).ncard := by
  obtain ⟨Q, hQ, h, he⟩ := interval hP hF
  rw [he, show faceRank P - faceRank F = faceRank Q by omega]
  apply (faceRank_le_ncard_corank_one hQ).trans_eq
  congr 1
  ext B
  exact and_congr_right fun _ => by omega

theorem above_nonempty (hP : IsPolytope P) (hF : IsFace P F) (hf : faceRank F ≤ r)
    (hr : r ≤ faceRank P) : (above P F r).Nonempty := by
  induction r, hf using Nat.le_induction with
  | base => exact ⟨F, ⟨hF, rfl⟩, Subset.rfl⟩
  | succ r _ ih =>
    obtain ⟨A, hA, ha⟩ := ih (by omega)
    have h := covers hP hA.1
    rw [hA.2] at h
    obtain ⟨B, hB, hb⟩ := (ncard_pos (above_fin hP A (r+1))).mp (by omega)
    exact ⟨B, hB, ha.trans hb⟩

/-- One face, its covers, and their other facets containing `F` give a
quadratic lower bound on a layer of any upper interval. -/
theorem layer_count (hP : IsPolytope P) (hF : IsFace P F) (hf : faceRank F ≤ r)
    (hr : r ≤ faceRank P) :
    (faceRank P - r) * (r - faceRank F) + 1 ≤ (above P F r).ncard := by
  obtain ⟨A, hA, hFA⟩ := above_nonempty hP hF hf hr
  let B := above P F r \ {A}
  let C := above P A (r+1)
  have hb : B.Finite := (above_fin hP F _).sdiff
  have hc : C.Finite := above_fin hP A _
  have h₁ (H) (hH : H ∈ C) : r - faceRank F ≤ {J ∈ B | J ⊆ H}.ncard := by
    have hh := hP.of_isFace hH.1.1
    have hl := facets hh (isFace_of_subset hF hH.1.1 (hFA.trans hH.2)) hH.1.2
    rw [hH.1.2] at hl
    have he : above H F r \ {A} ⊆ {J ∈ B | J ⊆ H} := by
      rintro J ⟨⟨⟨hj, hrj⟩, hf⟩, hn⟩
      exact ⟨⟨⟨⟨hH.1.1.trans hP hj, hrj⟩, hf⟩, hn⟩, hj.subset⟩
    apply le_trans _ (ncard_le_ncard he (hb.subset fun _ h => h.1))
    have ha : A ∈ above H F r :=
      ⟨⟨isFace_of_subset hA.1 hH.1.1 hH.2, hA.2⟩, hFA⟩
    rw [ncard_sdiff_singleton_of_mem ha]
    omega
  have h₂ (J) (hJ : J ∈ B) : {H ∈ C | J ⊆ H}.ncard ≤ 1 := by
    have hf : {H ∈ C | J ⊆ H}.Finite := hc.subset (fun _ h => h.1)
    apply (ncard_le_one hf).mpr
    rintro H ⟨hH, he⟩ K ⟨hK, hk⟩
    by_contra hn
    have he' : J ⊆ A := (subset_inter he hk).trans (cover_inter hP hA hH hK hn).subset
    exact hJ.2 (eq_of_rank hP hJ.1.1.1 hA.1 he' (hA.2.trans hJ.1.1.2.symm).le)
  have hu := double_count hc hb (fun H J => J ⊆ H) h₁ h₂
  have hl := covers hP hA.1
  rw [hA.2] at hl
  have he := (Nat.mul_le_mul_right _ hl).trans hu
  have hn := ncard_sdiff_singleton_add_one (show A ∈ above P F r from ⟨hA, hFA⟩)
    (above_fin hP _ _)
  unfold B at he
  omega

end TopComb.SkeletonConnectivity
