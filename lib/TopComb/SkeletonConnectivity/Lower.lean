module

public import TopComb.SkeletonConnectivity.Endpoint

/-! # The lower bound for every skeleton -/

@[expose] public section

namespace TopComb.SkeletonConnectivity
open Set Convex Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P A : Set E} {U : Set (Set E)} {c : Set E → Prop} {d k : ℕ}

theorem light_endpoint (hP : IsPolytope P) (hu : U ⊆ layer P 2)
    (hs : U.ncard < bound d 1) (ha : A ∈ layer P 2 \ U) :
    ∃ x ∈ P.extremePoints ℝ, x ∈ A ∧ (incident U x).ncard < d-1 := by
  obtain ⟨x, hx, hxa⟩ := exists_extremePoint_mem hP ha.1.1 (isEdge_of_layer ha.1).2.1
  obtain ⟨y, hy, hyx, hya⟩ := other_end hP ha.1 hx hxa
  have hf := (layer_fin hP _).subset hu
  have he := ncard_le_ncard (union_subset (incident_sub U x) (incident_sub U y)) hf
  rw [ncard_union_eq (disjoint_edge hP hu hx hyx ha hxa hya)
    (hf.subset (incident_sub U x)) (hf.subset (incident_sub U y))] at he
  by_cases h : (incident U x).ncard < d-1
  · exact ⟨x, hx, hxa, h⟩
  exact ⟨y, hy, hya, by unfold bound at hs; split at hs <;> omega⟩

theorem bound_zero (d) : bound d 0 = d := by simp [bound]

theorem painted_endpoint (hP : IsPolytope P) (hr : faceRank P = d+2) (hd : 2 ≤ d)
    (hu : U ⊆ layer P 2) (hs : U.ncard < bound (d+1) 1) (hc : Coherent P 2 U c)
    (ha : A ∈ layer P 2 \ U) :
    ∃ y ∈ P.extremePoints ℝ, y ∉ bad P U (d+1) ∧ (c A ↔ Paint P 2 U c y) := by
  obtain ⟨x, hx, hxa, hl⟩ := light_endpoint hP hu hs ha
  obtain ⟨B, hb, y, hy, hxb, hyb, hn⟩ := low_extension hP hr (by omega) hu hs hx hl ha hxa
  have hl' : (incident U x).ncard < bound d 0 := by rw [bound_zero]; omega
  have hy' : (incident U y).ncard < bound d 0 := by
    rw [bound_zero]
    have : ¬d+1 < 2 * (incident U y).ncard := fun h => hn ⟨hy, h⟩
    omega
  have h {J : Set E} := local_color (A := J) hP hr hu hc (vertices d) hx hl'
  exact ⟨y, hy, hn, (h ha hxa).symm.trans ((h hb hxb).trans
    (local_color hP hr hu hc (vertices d) hy hy' hb hyb).symm)⟩

/-- The edge case, including Proposition 4.1 of arXiv:0801.0939. -/
theorem edges (hd : 2 ≤ d) : AllJoined E (d+1) 1 := by
  intro P hP hr U hu hs c hc A ha B hb
  obtain ⟨x, hx, hx', he⟩ := painted_endpoint hP hr hd hu hs hc ha
  obtain ⟨y, hy, hy', hf⟩ := painted_endpoint hP hr hd hu hs hc hb
  have ht := delete_vertices hP hr
    (hP.extremePoints_finite.subset (show bad P U (d+1) ⊆ _ from fun _ h => h.1))
    (bad_count hP (by omega) hu hs)
  let T := {v : P.extremePoints ℝ | (v : E) ∉ bad P U (d+1)}
  have hl (v) (hv : v ∈ T) : 2 * (incident U (v : E)).ncard ≤ d+1 :=
    le_of_not_gt (fun h => hv ⟨v.2, h⟩)
  rw [he, hf]
  apply constant_paint hP hr hu hc (vertices d) ht
    (fun v hv => by rw [bound_zero]; have := hl _ hv; omega)
    _ (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hx' hy'
  intro v hv w hw hadj
  by_cases he : segment ℝ (v : E) w ∈ U
  · apply bridge hP hr (by omega) (by omega) hu v.2 w.2
      (fun he => hadj.ne (Subtype.ext he.symm)) (edge_rank hadj)
      (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    have hi : (incident U (v : E) ∩ incident U (w : E)).Nonempty :=
      ⟨_, ⟨he, left_mem_segment _ _ _⟩, he, right_mem_segment _ _ _⟩
    have hj (u : E) := ((layer_fin hP _).subset hu).subset (incident_sub U u)
    have hi' := (ncard_pos ((hj v).inter_of_left _)).mpr hi
    have hsum := ncard_union_add_ncard_inter _ _ (hj v) (hj w)
    have := hl _ hv
    have := hl _ hw
    simp [capacity]
    omega
  · exact bridge_single hP (by omega) ⟨edge_rank hadj, he⟩
      (left_mem_segment _ _ _) (right_mem_segment _ _ _)

/-- Simultaneous induction on dimension and face dimension. -/
theorem all_joined (hk : k < d) : AllJoined E d k := by
  induction k generalizing d with
  | zero => exact vertices _
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      rcases eq_or_ne (k+1) d with rfl | h
      · exact all_facets _
      rcases eq_or_ne k 0 with rfl | h'
      · exact edges (by omega)
      exact higher (by omega) (by omega) (ih (by omega))

/-- The universal lower bound in Theorem 1.1 of arXiv:0801.0939. -/
theorem lower (hP : IsPolytope P) (hd : affineDim P = d) (hk : k < d) :
    (skeleton P k).IsVertexConnected (bound d k) := by
  have hn : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
    omega
  have hr : faceRank P = d+1 := by rw [faceRank_of_nonempty hn, hd]
  apply connected_of_joined hP _ (all_joined hk _ hP hr)
  have h := layer_count hP (isFace_empty P) (r := k+1) (by simp) (by omega)
  rw [above_empty, hr, faceRank_empty, Nat.sub_zero, Nat.add_sub_add_right] at h
  have he : d ≤ (d-k) * (k+1) := by
    have h' : 1 ≤ d-k := by omega
    nlinarith [Nat.sub_add_cancel hk.le, Nat.mul_le_mul_right k h']
  unfold bound
  split <;> nlinarith

end TopComb.SkeletonConnectivity
