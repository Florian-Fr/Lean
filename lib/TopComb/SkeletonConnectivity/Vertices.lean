module

public import TopComb.SkeletonConnectivity.Higher

/-! # The vertex case and deletion of vertices -/

@[expose] public section

namespace TopComb.SkeletonConnectivity
open Set Convex Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P A : Set E} {d : ℕ}

theorem delete_vertices (hP : IsPolytope P) (hd : faceRank P = d+1) {T : Set E}
    (ht : T.Finite) (hs : T.ncard < d) :
    ((graph P).induce {v : P.extremePoints ℝ | (v : E) ∉ T}).Preconnected := by
  have hp := nonempty_of_rank (show 0 < faceRank P by omega)
  rw [faceRank_of_nonempty hp] at hd
  let S : Set (P.extremePoints ℝ) := Subtype.val ⁻¹' T
  have hf : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have hc : S.ncard ≤ T.ncard := by
    rw [← ncard_image_of_injective S Subtype.val_injective]
    exact ncard_le_ncard (image_preimage_subset _ _) ht
  apply (SimpleGraph.isVertexConnected_iff.mp (isVertexConnected_graph hP hp)).2 (s := S)
  rw [← S.toFinite.cast_ncard_eq]
  exact_mod_cast (show S.ncard < affineDim P by omega)

theorem vertex_form (hP : IsPolytope P) (ha : A ∈ layer P 1) :
    ∃ v ∈ P.extremePoints ℝ, A = {v} := by
  obtain ⟨v, hv, hvA⟩ := exists_extremePoint_mem hP ha.1
    (nonempty_of_rank (by rw [ha.2]; decide))
  have he := eq_of_rank hP ((isFace_singleton_iff hP).mpr hv) ha.1
    (singleton_subset_iff.mpr hvA) (by rw [ha.2, faceRank_singleton])
  exact ⟨v, hv, he.symm⟩

/-- The base of induction is Balinski's theorem. -/
theorem vertices (d : ℕ) : AllJoined E d 0 := by
  intro P hP hd U hu hs c hc A ha B hb
  have he (d) : bound d 0 = d := by simp [bound]
  rw [he] at hs
  let T := {x ∈ P.extremePoints ℝ | {x} ∈ U}
  have ht := hP.extremePoints_finite.subset (show T ⊆ _ from fun _ hx => hx.1)
  have hT : T.ncard < d := by
    rw [← ncard_image_of_injective T (singleton_injective (α := E))]
    refine (ncard_le_ncard ?_ ((layer_fin hP _).subset hu)).trans_lt hs
    rintro _ ⟨v, hv, rfl⟩
    exact hv.2
  obtain ⟨x, hx, rfl⟩ := vertex_form hP ha.1
  obtain ⟨y, hy, rfl⟩ := vertex_form hP hb.1
  refine constant_of_preconnected (delete_vertices hP hd ht hT)
    (fun v => c {v.val}) ?_ (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
    (fun h => ha.2 h.2) (fun h => hb.2 h.2)
  intro v hv w hw h
  exact hc _ ⟨⟨(isFace_singleton_iff hP).mpr v.2, faceRank_singleton _⟩,
    fun he => hv ⟨v.2, he⟩⟩ _ ⟨⟨(isFace_singleton_iff hP).mpr w.2, faceRank_singleton _⟩,
    fun he => hw ⟨w.2, he⟩⟩ ⟨_, edge_rank h, singleton_subset_iff.mpr (left_mem_segment _ _ _),
      singleton_subset_iff.mpr (right_mem_segment _ _ _)⟩

omit [FiniteDimensional ℝ E] in
/-- The facet case is a complete graph. -/
theorem all_facets (k : ℕ) : AllJoined E (k+1) k := by
  intro P hP hd U hu hs c hc A ha B hb
  exact hc _ ha _ hb ⟨P, ⟨isFace_self _, hd⟩, ha.1.1.subset, hb.1.1.subset⟩

end TopComb.SkeletonConnectivity
