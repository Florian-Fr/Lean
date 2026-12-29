module

public import TopComb.SkeletonConnectivity.Simplex
public import TopComb.Polytopes.Bipyramids

/-! # The sharp cut in codimension two -/

@[expose] public section

namespace TopComb.SkeletonConnectivity
open Set Convex Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P A H : Set E} {x y : E} {d r m : ℕ}

/-- Choose apexes on a line through a point in the relative interior. -/
theorem apexes (hp : IsPolytope P) (hn : P.Nonempty) (hd : affineDim P < Module.finrank ℝ E) :
    ∃ x y, IsBipyramidPair P x y := by
  obtain ⟨z, hz⟩ := hn.intrinsicInterior hp.convex
  obtain ⟨u, hu⟩ : ∃ u, u ∉ vectorSpan ℝ P := by
    by_contra! h
    have ht : vectorSpan ℝ P = ⊤ := eq_top_iff.mpr (fun x _ => h x)
    rw [affineDim_def, ht, finrank_top] at hd
    omega
  have hm := subset_affineSpan ℝ P (intrinsicInterior_subset hz)
  refine ⟨u + z, z - u, ?_, ?_, z, ?_, hz⟩
  · intro he
    have ht := AffineSubspace.vsub_mem_direction he hm
    rw [direction_affineSpan, vsub_eq_sub, add_sub_cancel_right] at ht
    exact hu ht
  · intro he
    have ht := AffineSubspace.vsub_mem_direction hm he
    rw [direction_affineSpan, vsub_eq_sub, sub_sub_cancel] at ht
    exact hu ht
  · exact ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by module⟩

omit [FiniteDimensional ℝ E] in
theorem not_both (hp : IsPolytope P) (he : IsBipyramidPair P x y)
    (hh : IsFace (bipyramid P x y) H) (hne : H ≠ bipyramid P x y)
    (hx : x ∈ H) (hy : y ∈ H) : False := by
  obtain ⟨z, hz, hi⟩ := he.exists_mem
  have hc := hh.convex (isPolytope_bipyramid hp x y).convex
  have hzH := hc.segment_subset hx hy (openSegment_subset_segment ℝ x y hz)
  have hs : P ⊆ bipyramid P x y := subset_union_left.trans (subset_convexHull _ _)
  have h := TopComb.Polytope.subset_of_isFace_of_mem_intrinsicInterior hh hs hzH hi
  exact hne (hh.subset.antisymm
    (convexHull_min (union_subset h (insert_subset hx (singleton_subset_iff.mpr hy))) hc))

theorem apex_face (hp : IsPolytope P) (hn : P.Nonempty) (he : IsBipyramidPair P x y) :
    IsFace (bipyramid P x y) {x} ∧ IsFace (bipyramid P x y) {y} := by
  have h₀ := hn.ne_empty.symm
  exact ⟨((he.isFace_iff hp).mpr
    ⟨∅, ⟨isFace_empty _, h₀⟩, .inr (.inl (pyramid_empty x).symm)⟩).1,
    ((he.isFace_iff hp).mpr
      ⟨∅, ⟨isFace_empty _, h₀⟩, .inr (.inr (pyramid_empty y).symm)⟩).1⟩

/-- On removing the facets of the base, each remaining face of the target rank
contains an apex. -/
theorem apex_side (hp : IsPolytope P) (he : IsBipyramidPair P x y)
    (hd : r < faceRank (bipyramid P x y)) (ha : A ∈ layer (bipyramid P x y) r \ layer P r) :
    x ∈ A ∨ y ∈ A := by
  have hn : A ≠ bipyramid P x y := fun h => hd.ne (ha.1.2.symm.trans (congrArg faceRank h))
  obtain ⟨F, hf, rfl | rfl | rfl⟩ := (he.isFace_iff hp).mp ⟨ha.1.1, hn⟩
  · exact (ha.2 ⟨hf.1, ha.1.2⟩).elim
  · left
    rw [pyramid_eq_convexHull_union]
    exact subset_convexHull _ _ (Or.inr rfl)
  · right
    rw [pyramid_eq_convexHull_union]
    exact subset_convexHull _ _ (Or.inr rfl)

/-- A bipyramid over a simplex has a cut of size `d` in `G_{d-2}`.
This is the polar example of Proposition 3.1 of arXiv:0801.0939. -/
theorem bipyramid_upper (hp : IsSimplex P) (he : IsBipyramidPair P x y)
    (hr : faceRank P = r+2) (hc : (skeleton (bipyramid P x y) r).IsVertexConnected m) :
    m ≤ r+2 := by
  have hn := nonempty_of_rank (show 0 < faceRank P by omega)
  have hb := isPolytope_bipyramid hp.1 x y
  have hd : faceRank (bipyramid P x y) = r+3 := by
    have hne : (bipyramid P x y).Nonempty :=
      hn.mono (subset_union_left.trans (subset_convexHull ℝ _))
    rw [faceRank_of_nonempty hne, he.affineDim_bipyramid]
    rw [faceRank_of_nonempty hn] at hr
    omega
  by_contra! hm
  have hs : layer P (r+1) ⊆ layer (bipyramid P x y) (r+1) := by
    intro A ha
    have he' : A ≠ P := fun h => (by omega : r+2 ≠ r+1)
      (hr.symm.trans ((congrArg faceRank h.symm).trans ha.2))
    exact ⟨((he.isFace_iff hp.1).mpr ⟨A, ⟨ha.1, he'⟩, .inl rfl⟩).1, ha.2⟩
  have hj := joined_of_connected hb hc hs (by rw [simplex_layer hp hr]; exact hm)
  have hnot (H) (hH : H ∈ layer (bipyramid P x y) (r+1+1)) :=
    not_both hp.1 he hH.1 (by
      intro h
      have := hH.2
      rw [h, hd] at this
      omega)
  have step {A B} (ha : A ∈ layer (bipyramid P x y) (r+1) \ layer P (r+1))
      (h : Together (bipyramid P x y) (r+1) A B) (hx : x ∈ B) : x ∈ A := by
    obtain ⟨H, hH, hA, hB⟩ := h
    exact (apex_side hp.1 he (by omega) ha).resolve_right (fun hy => hnot H hH (hB hx) (hA hy))
  have hcol : Coherent (bipyramid P x y) (r+1) (layer P (r+1)) (fun A => x ∈ A) := by
    rintro A ha B hb ⟨H, hH, hA, hB⟩
    exact ⟨step hb ⟨H, hH, hB, hA⟩, step ha ⟨H, hH, hA, hB⟩⟩
  obtain ⟨hx, hy⟩ := apex_face hp.1 hn he
  obtain ⟨A, ha, hxA⟩ := above_nonempty hb hx (r := r+1) (by simp) (by omega)
  obtain ⟨B, hb, hyB⟩ := above_nonempty hb hy (r := r+1) (by simp) (by omega)
  have ha' : A ∉ layer P (r+1) :=
    fun h => he.left_notMem (subset_affineSpan ℝ P (h.1.subset (hxA rfl)))
  have hb' : B ∉ layer P (r+1) :=
    fun h => he.right_notMem (subset_affineSpan ℝ P (h.1.subset (hyB rfl)))
  have hxB := (hj _ hcol A ⟨ha, ha'⟩ B ⟨hb, hb'⟩).mp (hxA rfl)
  exact not_both hp.1 he hb.1 (by
    intro h
    have := hb.2
    rw [h, hd] at this
    omega) hxB (hyB rfl)

end TopComb.SkeletonConnectivity
