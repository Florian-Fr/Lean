module

public import TopComb.SkeletonConnectivity.Heavy

/-! # Lifting through edges in dimensions at least two -/

@[expose] public section

namespace TopComb.SkeletonConnectivity
open Set Convex Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P A J : Set E} {r d k : ℕ}

/-- The vertex graph outside a face is connected by increasing paths for a
functional with its minimum on the face. -/
theorem outside (hP : IsPolytope P) (hJ : IsFace P J) :
    ((graph P).induce {v : P.extremePoints ℝ | (v : E) ∉ J}).Preconnected := by
  let T : Set (P.extremePoints ℝ) := {v | (v : E) ∉ J}
  obtain ⟨f, hf⟩ : ∃ f : E →ₗ[ℝ] ℝ, ∀ x ∈ P, x ∉ J → ∀ y ∈ J, f y < f x := by
    rcases J.eq_empty_or_nonempty with rfl | hn
    · exact ⟨0, by simp⟩
    obtain ⟨g, hg⟩ := hJ hn
    refine ⟨-g.toLinearMap, fun x hx hx' y hy => neg_lt_neg ?_⟩
    change g x < g y
    rw [hg] at hx' hy
    exact (hy.2 x hx).lt_of_ne (fun he => hx' ⟨hx, fun z hz => (hy.2 z hz).trans_eq he.symm⟩)
  have hp (x : P.extremePoints ℝ) (hx : x ∈ T) (w : P.extremePoints ℝ)
      (h : f x ≤ f w) : w ∈ T := fun hw => h.not_gt (hf x x.2.1 hx w hw)
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨u, hu, hu', hum, -, hr⟩ := exists_reachable_max hP (isFace_self P) f
    x x.2.1 hx (fun w _ h => hp _ hx w h.le)
  obtain ⟨v, hv, hv', hvm, -, hs⟩ := exists_reachable_max hP (isFace_self P) f
    y y.2.1 hy (fun w _ h => hp _ hy w h.le)
  have he : IsFace P {a ∈ P | ∀ b ∈ P, f b ≤ f a} := fun _ => ⟨f.toContinuousLinearMap, rfl⟩
  exact (hr.trans (reachable_of_isFace hP he (A := T)
    (fun w hw => hp x hx w (hw.2 _ x.2.1)) ⟨hu', hum⟩ ⟨hv', hvm⟩)).trans hs.symm

theorem outside_vertex (hP : IsPolytope P) (ha : IsFace P A) (hj : IsFace P J)
    (h : faceRank J < faceRank A) : ∃ v ∈ P.extremePoints ℝ, v ∉ J ∧ v ∈ A := by
  by_contra! hn
  apply h.not_ge
  apply rank_le hP ha hj
  rw [(hP.of_isFace ha).convexHull_extremePoints]
  refine convexHull_min ?_ (hj.convex hP.convex)
  intro x hx
  obtain ⟨hx, hxA⟩ := (mem_extremePoints_face ha).mp hx
  by_contra h'
  exact hn x hx h' hxA

omit [FiniteDimensional ℝ E] in
theorem edge_rank {v w : P.extremePoints ℝ} (h : (graph P).Adj v w) :
    segment ℝ (v : E) w ∈ layer P 2 := by
  obtain ⟨he, hn, hd⟩ := isEdge_segment (graph_adj_iff_mem_neighbors.mp h)
  exact ⟨he, by rw [faceRank_of_nonempty hn, hd]⟩

/-- Inductive step for faces of dimension at least two, including codimension two. -/
theorem higher (hk : 1 ≤ k) (hd : k+1 ≤ d) (ih : AllJoined E d k) :
    AllJoined E (d+1) (k+1) := by
  intro P hP hr U hu hU c hc A ha B hb
  obtain ⟨J, hJ, hj, hs⟩ := heavy_cover hP (by omega) hu (heavy_budget hk hd hU)
  obtain ⟨x, hx, hxJ, hxA⟩ := outside_vertex hP ha.1.1 hJ (by rw [ha.1.2]; exact hj)
  obtain ⟨y, hy, hyJ, hyB⟩ := outside_vertex hP hb.1.1 hJ (by rw [hb.1.2]; exact hj)
  rw [← local_color hP hr hu hc ih hx (hs x hx hxJ) ha hxA,
    ← local_color hP hr hu hc ih hy (hs y hy hyJ) hb hyB]
  apply constant_paint hP hr hu hc ih (outside hP hJ) (fun v hv => hs _ v.2 hv)
    _ (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxJ hyJ
  intro v _ w _ hadj
  apply bridge hP hr (by omega) (by omega) hu v.2 w.2
    (fun he => hadj.ne (Subtype.ext he.symm)) (edge_rank hadj)
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  exact (ncard_le_ncard (union_subset (incident_sub _ _) (incident_sub _ _))
    ((layer_fin hP _).subset hu)).trans_lt (hU.trans_le (capacity_ge hk hd))

end TopComb.SkeletonConnectivity
