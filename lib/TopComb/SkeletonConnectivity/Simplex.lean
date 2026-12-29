module

public import TopComb.SkeletonConnectivity.Lower
public import TopComb.Polytopes.Joins

/-! # A simplex attains the degree bound -/

@[expose] public section

namespace TopComb.SkeletonConnectivity
open Set Convex Polytopes

/-- A simplex of rank `r` in coordinate space of dimension `r`. -/
theorem simplex_model (r : ℕ) (hr : 0 < r) :
    ∃ P : Set (Fin r → ℝ), IsSimplex P ∧ faceRank P = r := by
  let p := Pi.basisFun ℝ (Fin r)
  have hi := p.linearIndependent.affineIndependent ℝ
  have hf := finite_range p
  refine ⟨convexHull ℝ (range p), ⟨⟨hf.toFinset, by rw [hf.coe_toFinset]⟩,
    hi.range.mono extremePoints_convexHull_subset⟩, ?_⟩
  have hn : (range p).Nonempty := ⟨_, ⟨0, hr⟩, rfl⟩
  rw [faceRank_convexHull, faceRank_of_nonempty hn, affineDim_def,
    hi.finrank_vectorSpan (n := r-1) (by rw [Fintype.card_fin]; omega)]
  omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P A H : Set E} {r d k m : ℕ}

omit [FiniteDimensional ℝ E] in
theorem simplex_face (hP : IsSimplex P) (ha : IsFace P A) : IsSimplex A :=
  ⟨hP.1.of_isFace ha, hP.2.mono fun _ h => ((mem_extremePoints_face ha).mp h).1⟩

/-- Each cover of a simplex face uses a distinct vertex outside it. -/
theorem simplex_covers (hP : IsSimplex P) (ha : A ∈ layer P r) :
    (above P A (r+1)).ncard ≤ faceRank P - r := by
  let V := P.extremePoints ℝ \ A.extremePoints ℝ
  have hf : V.Finite := hP.1.extremePoints_finite.sdiff
  have he : V.ncard = faceRank P - r := by
    have hs : A.extremePoints ℝ ⊆ P.extremePoints ℝ :=
      fun _ h => ((mem_extremePoints_face ha.1).mp h).1
    unfold V
    rw [ncard_sdiff' hs hP.1.extremePoints_finite, (isSimplex_iff_ncard_extremePoints hP.1).mp hP,
      (isSimplex_iff_ncard_extremePoints (hP.1.of_isFace ha.1)).mp (simplex_face hP ha.1), ha.2]
  have hl (H) (hh : H ∈ above P A (r+1)) : 1 ≤ {x ∈ V | x ∈ H}.ncard := by
    obtain ⟨x, hx, hn, hm⟩ := outside_vertex hP.1 hh.1.1 ha.1 (by rw [ha.2, hh.1.2]; omega)
    have ht : {x ∈ V | x ∈ H}.Finite := hf.subset fun _ h => h.1
    exact (ncard_pos ht).mpr ⟨x, ⟨hx, fun h => hn h.1⟩, hm⟩
  have hu (x) (hx : x ∈ V) : {H ∈ above P A (r+1) | x ∈ H}.ncard ≤ 1 := by
    have ht : {H ∈ above P A (r+1) | x ∈ H}.Finite :=
      (above_fin hP.1 _ _).subset fun _ h => h.1
    apply (ncard_le_one ht).mpr
    rintro F ⟨hF, hxF⟩ J ⟨hJ, hxJ⟩
    by_contra hn
    exact hx.2 ((mem_extremePoints_face ha.1).mpr
      ⟨hx.1, (cover_inter hP.1 ha hF hJ hn).subset ⟨hxF, hxJ⟩⟩)
  simpa [he] using double_count (above_fin hP.1 _ _) hf (fun H x => x ∈ H) hl hu

theorem simplex_layer (hP : IsSimplex P) (hr : faceRank P = r+1) :
    (layer P r).ncard = r+1 := by
  have h := (isSimplex_iff_ncard_corank_one hP.1).mp hP
  rw [hr] at h
  simpa [layer] using h

/-- A vertex of the skeleton graph of a simplex has at most `(k+1)(d-k)`
neighbors. Removing those neighbors isolates the vertex. -/
theorem simplex_upper (hP : IsSimplex P) (hd : faceRank P = d+1) (hk : k < d)
    (hc : (skeleton P k).IsVertexConnected m) : m ≤ (k+1)*(d-k) := by
  obtain ⟨A, ha, -⟩ := above_nonempty hP.1 (isFace_empty P) (r := k+1) (by simp) (by omega)
  let U := {B ∈ layer P (k+1) | B ≠ A ∧ Together P (k+1) A B}
  have hu : U ⊆ layer P (k+1) := fun _ h => h.1
  have hf := (layer_fin hP.1 _).subset hu
  let C := above P A (k+1+1)
  have hl (B) (hb : B ∈ U) : 1 ≤ {H ∈ C | B ⊆ H}.ncard := by
    obtain ⟨H, hh, ha, he⟩ := hb.2.2
    have ht : {H ∈ C | B ⊆ H}.Finite := (above_fin hP.1 _ _).subset fun _ h => h.1
    exact (ncard_pos ht).mpr ⟨H, ⟨hh, ha⟩, he⟩
  have hr (H) (hh : H ∈ C) : {B ∈ U | B ⊆ H}.ncard ≤ k+1 := by
    have hs := simplex_face hP hh.1.1
    have he := simplex_layer hs hh.1.2
    have hA : A ∈ layer H (k+1) := ⟨isFace_of_subset ha.1 hh.1.1 hh.2, ha.2⟩
    have hsub : {B ∈ U | B ⊆ H} ⊆ layer H (k+1) \ {A} :=
      fun _ h => ⟨⟨isFace_of_subset h.1.1.1 hh.1.1 h.2, h.1.1.2⟩, h.1.2.1⟩
    apply le_trans (ncard_le_ncard hsub (layer_fin hs.1 _).sdiff)
    rw [ncard_sdiff_singleton_of_mem hA, he]
    omega
  have h₁ := double_count hf (above_fin hP.1 _ _) (fun B H => B ⊆ H) hl hr
  have h₂ := simplex_covers hP ha
  rw [hd, Nat.add_sub_add_right] at h₂
  have h₃ : U.ncard ≤ (k+1)*(d-k) := by
    rw [mul_comm (k+1)]
    simpa using h₁.trans (Nat.mul_le_mul_right _ h₂)
  by_contra! hn
  have hj := joined_of_connected hP.1 hc hu (h₃.trans_lt hn)
  have hcolor : Coherent P (k+1) U (fun B => B = A) := by
    intro F hf J hj he
    obtain ⟨H, hH, hF, hJ⟩ := he
    constructor
    · rintro rfl
      exact by_contra fun h => hj.2 ⟨hj.1, h, H, hH, hF, hJ⟩
    · rintro rfl
      exact by_contra fun h => hf.2 ⟨hf.1, h, H, hH, hJ, hF⟩
  have hs : layer P (k+1) ⊆ insert A U := by
    intro B hb
    by_cases he : B ∈ U
    · exact mem_insert_of_mem _ he
    exact Or.inl ((hj _ hcolor A ⟨ha, fun h => h.2.1 rfl⟩ B ⟨hb, he⟩).mp rfl)
  have hl' := (ncard_le_ncard hs (hf.insert A)).trans (ncard_insert_le A U)
  have hf' : Finite (layer P (k+1)) := layer_fin hP.1 _
  have hm := hc.add_one_le_card
  rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq] at hm
  have : m+1 ≤ (layer P (k+1)).ncard := by exact_mod_cast hm
  omega

end TopComb.SkeletonConnectivity
