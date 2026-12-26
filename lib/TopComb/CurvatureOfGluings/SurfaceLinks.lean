module

public import TopComb.CurvatureOfGluings.CirclesAndArcs
public import TopComb.CurvatureOfGluings.FaceLinks

/-!
# The link condition for polyhedral surfaces

Let `P` be a locally finite polyhedral space that is glued from convex Euclidean polygons and edges.

* `curvatureLE_zero_iff_isVertex_addCircle`: `P` has curvature at most `0` if and only if the link
  of no vertex contains an isometric copy of a circle of length less than `2π`.
* `IsPureTwoDimensional`: every point of `P` belongs to a two-dimensional cell.
* `curvatureGE_zero_iff_circle_or_segment`: a space `P` with this property has curvature at least
  `0` if and only if the link of every vertex is a circle of length at most `2π` or a segment of
  length at most `π`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 3.2 and 4.2.3.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.ConeCurvature
  TopComb.PolyhedralSpaces TopComb.Discontinuity
open scoped ENNReal Topology RealInnerProductSpace

namespace TopComb.CurvatureOfGluings

universe u

/-! ### Directions in convex bodies -/

section Bodies

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E} {p : E}

/-- The directions of a convex set `S` at `p` are the directions of the points of `S`. -/
theorem normalize_mem_directions (hS : Convex ℝ S) (hp : p ∈ S) {q : E} (hq : q ∈ S)
    (hne : q - p ≠ 0) :
    AngSphere.normalize (q - p) hne ∈ (ConeCharts.euclidean E).directions S p := by
  have h0 := norm_pos_iff.2 hne
  change ∀ᶠ r in 𝓝[>] (0 : ℝ), _
  filter_upwards [Ioo_mem_nhdsGT h0] with r hr
  rw [ConeCharts.exp_euclidean p hr.1.le, AngSphere.coe_normalize, smul_smul]
  have h1 : p + (r * ‖q - p‖⁻¹) • (q - p) = AffineMap.lineMap p q (r * ‖q - p‖⁻¹) := by
    rw [AffineMap.lineMap_apply_module', add_comm]
  rw [h1]
  refine hS.segment_subset hp hq ?_
  rw [segment_eq_image_lineMap]
  refine ⟨_, ⟨by have := hr.1; positivity, ?_⟩, rfl⟩
  rw [← div_eq_mul_inv, div_le_one h0]
  exact hr.2.le

/-- At a point `p` of a convex set with interior points in the plane there is a second direction
that is not opposite to a given one. -/
theorem exists_direction_ne (hE : Module.finrank ℝ E = 2) (hS : Convex ℝ S)
    (hi : (interior S).Nonempty) (hp : p ∈ S) (v : AngSphere E) :
    ∃ w ∈ (ConeCharts.euclidean E).directions S p, w ≠ v ∧ dist v w < π := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by lia)
  obtain ⟨u, hu, huv⟩ : ∃ u : E, u ≠ 0 ∧ ⟪(v : E), u⟫ = 0 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (v : E))
    rw [finrank_span_singleton v.coe_ne_zero, hE] at h1
    have : Nontrivial (ℝ ∙ (v : E))ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by lia)
    obtain ⟨u, hu⟩ := exists_ne (0 : (ℝ ∙ (v : E))ᗮ)
    exact ⟨u, by simpa using hu, Submodule.mem_orthogonal_singleton_iff_inner_right.1 u.2⟩
  -- a point of the body that is not on the line through `p` in the direction `v`
  obtain ⟨q, hq, hqu⟩ : ∃ q ∈ S, ⟪q - p, u⟫ ≠ 0 := by
    obtain ⟨q, hq⟩ := hi
    by_cases h : ⟪q - p, u⟫ = 0
    · have h1 : Tendsto (fun r : ℝ => q + r • u) (𝓝[>] 0) (𝓝 q) := by
        have : Tendsto (fun r : ℝ => q + r • u) (𝓝 0) (𝓝 (q + (0 : ℝ) • u)) :=
          (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
        rw [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      obtain ⟨r, hr, hr0⟩ :=
        ((h1.eventually (isOpen_interior.mem_nhds hq)).and self_mem_nhdsWithin).exists
      have hr0 : 0 < r := hr0
      refine ⟨_, interior_subset hr, ?_⟩
      rw [add_sub_right_comm, inner_add_left, h, zero_add, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      have := norm_pos_iff.2 hu
      positivity
    · exact ⟨q, interior_subset hq, h⟩
  have hne : q - p ≠ 0 := fun h => hqu (by rw [h, inner_zero_left])
  have key : ⟪(AngSphere.normalize (q - p) hne : E), u⟫ ≠ 0 := by
    rw [AngSphere.coe_normalize, real_inner_smul_left]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hne)) hqu
  refine ⟨_, normalize_mem_directions hS hp hq hne, fun h => key (h ▸ huv),
    lt_of_le_of_ne (AngSphere.dist_le_pi _ _) fun h => ?_⟩
  have h1 : AngSphere.normalize (q - p) hne = -v := by
    rw [← dist_eq_zero, dist_comm, AngSphere.dist_neg_left, h, sub_self]
  rw [h1, AngSphere.coe_neg, inner_neg_left, huv, neg_zero] at key
  exact key rfl

end Bodies

/-! ### Links of surfaces -/

section Surfaces

variable {P T : Type u} {E : T → Type u} [∀ t, NormedAddCommGroup (E t)]
  [∀ t, InnerProductSpace ℝ (E t)] [∀ t, FiniteDimensional ℝ (E t)]
  {D : ∀ t, Set (E t)} {H : ∀ t, Set (E t × E t)} {A : T → Type u} {C : CellAtlas P D A}

/-- **The link condition at the vertices, nonpositive curvature** (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Theorem 4.2.14 (2)): a locally finite polyhedral space of
dimension at most two has curvature at most `0` if and only if the link of no vertex contains an
isometric copy of a circle of length less than `2π`. -/
theorem curvatureLE_zero_iff_isVertex_addCircle [MetricSpace P] (h : C.IsPolyhedral 0 H)
    (hC : C.IsGlued) (hdim : ∀ t, Module.finrank ℝ (E t) ≤ 2)
    (hfin : ∀ x, {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite) :
    CurvatureLE 0 P ↔ ∀ x, IsVertex C x → ∀ ℓ > 0, ℓ < 2 * π →
      ∀ f : AddCircle ℓ → C.Link (fun t => ConeCharts.euclidean (E t)) x, ¬ Isometry f :=
  (curvatureLE_zero_iff_isVertex h hC (.of_finite h hfin _)).trans (forall_congr' fun x =>
    imp_congr_right fun _ => isCATSpace_kCone_link_iff h _
      (fun t _ => isSphereLike_angSphere (hdim t)) (hfin x))

/-- Every point belongs to a two-dimensional cell. -/
def IsPureTwoDimensional (C : CellAtlas P D A) : Prop :=
  ∀ x, ∃ (t : T) (a : A t), x ∈ range (C.chart a) ∧ Module.finrank ℝ (E t) = 2 ∧
    (interior (D t)).Nonempty

omit [∀ t, FiniteDimensional ℝ (E t)] in
/-- Every direction belongs to a two-dimensional cell. -/
theorem IsPureTwoDimensional.exists_carries_link (hpure : IsPureTwoDimensional C) {x : P} {ρ : ℝ}
    (hρ : C.IsConeRadius (fun t => ConeCharts.euclidean (E t)) x ρ)
    (ξ : C.Link (fun t => ConeCharts.euclidean (E t)) x) :
    ∃ (t : T) (p : E t) (a : C.LinkCell x ⟨t, p⟩) (v : AngSphere (E t)),
      Module.finrank ℝ (E t) = 2 ∧ (interior (D t)).Nonempty ∧
        (C.linkAtlas (fun t => ConeCharts.euclidean (E t)) x).Carries a v ξ := by
  have hr : ρ / 2 ∈ Ioo 0 ρ := ⟨by linarith [hρ.pos], by linarith [hρ.pos]⟩
  obtain ⟨y, hy⟩ := hρ.exists_hasPolar hr ξ
  obtain ⟨t, a, ha, ht, hi⟩ := hpure y
  obtain ⟨q, hq⟩ := CellAtlas.mem_range_chart_iff.1 ha
  obtain ⟨p, hp, w, hw, -⟩ := hρ.exists_carries_of_hasPolar hr hy hq
  exact ⟨t, p, ⟨a, hp⟩, w, ht, hi, hw⟩

/-- If every point belongs to a two-dimensional cell, then the links have no isolated points. -/
theorem IsPureTwoDimensional.neBot_link (hpure : IsPureTwoDimensional C) (h : C.IsPolyhedral 0 H)
    {x : P} {ρ : ℝ} (hρ : C.IsConeRadius (fun t => ConeCharts.euclidean (E t)) x ρ)
    (ξ : C.Link (fun t => ConeCharts.euclidean (E t)) x) : (𝓝[≠] ξ).NeBot := by
  obtain ⟨t, p, a, v, ht, hi, hv⟩ := hpure.exists_carries_link hρ ξ
  have hD : IsPolyhedralSet (D t) := h.shape_eq t ▸ isPolyhedralSet_polyhedron (h.finite t)
  have hconv : Convex ℝ (D t) := h.shape_eq t ▸ convex_polyhedron (H t)
  obtain ⟨w, hw, hwv, hd⟩ := exists_direction_ne ht hconv hi a.2.mem v
  obtain ⟨-, K, -⟩ : IsSphereLike 2 (AngSphere (E t)) := isSphereLike_angSphere ht.le
  rw [← mem_closure_iff_nhdsWithin_neBot, EMetric.mem_closure_iff]
  intro ε hε
  have hvw := dist_pos.2 hwv.symm
  obtain ⟨s, hs, hsε⟩ : ∃ s ∈ Ioo 0 (dist v w), ENNReal.ofReal s < ε := by
    have h1 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
      have := ENNReal.continuous_ofReal.tendsto 0
      rw [ENNReal.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨s, h2, h3⟩ := ((h1.eventually_lt_const hε).and (Ioo_mem_nhdsGT hvw)).exists
    exact ⟨s, h3, h2⟩
  have hd1 : √1 * dist v w < π := by rwa [sqrt_one, one_mul]
  obtain ⟨m, h1, h2⟩ := K.exists_between hd1 (Ioo_subset_Icc_self hs)
  have hm : m ∈ CellAtlas.linkShape D (fun t => ConeCharts.euclidean (E t)) ⟨t, p⟩ :=
    ConeCharts.mem_of_between K ((ConeCharts.euclidean (E t)).isPolyhedralSet_directions hD
      a.2.mem) hv.mem hw hd1 (by rw [h1, h2]; ring)
  obtain ⟨η, hη⟩ := CellAtlas.exists_carries
    (C := C.linkAtlas (fun t => ConeCharts.euclidean (E t)) x) hm a
  refine ⟨η, fun h3 => ?_, ?_⟩
  · have h3 : η = ξ := h3
    have h4 : m = v := hη.unique (h3 ▸ hv)
    rw [h4, dist_self] at h1
    exact hs.1.ne h1
  · refine ((C.isGlued_linkAtlas _ x).edist_le_dist hv hη).trans_lt ?_
    exact h1 ▸ hsε

/-- **Links of surfaces with a lower curvature bound**: let `P` be glued from convex Euclidean
polygons such that every point belongs to a two-dimensional cell and to only finitely many cells.
The cone over the link of `x` has curvature at least `0` if and only if the link is a circle of
length at most `2π` or a segment of length at most `π`. -/
theorem isCBBSpace_kCone_link_iff (h : C.IsPolyhedral 0 H)
    (hdim : ∀ t, Module.finrank ℝ (E t) ≤ 2) (hpure : IsPureTwoDimensional C) {x : P}
    (hx : {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite) :
    IsCBBSpace 0 (KCone 0 (C.Link (fun t => ConeCharts.euclidean (E t)) x)) ↔
      (∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ 2 * π ∧
          Nonempty (C.Link (fun t => ConeCharts.euclidean (E t)) x ≃ᵢ AddCircle ℓ)) ∨
        ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ π ∧
          Nonempty (C.Link (fun t => ConeCharts.euclidean (E t)) x ≃ᵢ Icc (0 : ℝ) ℓ) := by
  let K (t : T) : ConeCharts 0 (E t) := ConeCharts.euclidean (E t)
  have hK : ∀ t p, IsSphereLike 2 ((K t).Base p) := fun t _ => isSphereLike_angSphere (hdim t)
  obtain ⟨𝓡, h𝓡, hL⟩ := h.exists_hasPattern_linkAtlas K hx
  have hC := C.isGlued_linkAtlas K x
  let _ : EMetricSpace (C.Link K x) := hL.emetricSpace hC
  have := finite_linkCell hx
  choose hc K' hK' using fun i : Σ t, E t => hK i.1 i.2
  obtain ⟨ρ, hρ⟩ := h.exists_isConeRadius_of_finite K
    (by simpa only [CellAtlas.mem_range_chart_iff] using hx)
  have : Nonempty (C.Link K x) := by
    obtain ⟨t, a, ha, ht, hi⟩ := hpure x
    obtain ⟨p, hp⟩ := CellAtlas.mem_range_chart_iff.1 ha
    have : Nontrivial (E t) := Module.nontrivial_of_finrank_pos (R := ℝ) (by lia)
    obtain ⟨v, hv⟩ := exists_ne (0 : E t)
    obtain ⟨w, hw, -⟩ := exists_direction_ne ht (h.shape_eq t ▸ convex_polyhedron (H t)) hi hp.mem
      (AngSphere.normalize v hv)
    exact ⟨(C.linkAtlas K x).chart (⟨a, hp⟩ : C.LinkCell x ⟨t, p⟩) ⟨w, hw⟩⟩
  exact isCBBSpace_kCone_iff_circle_or_segment hL h𝓡 hC
    (fun i hi => (h𝓡.shape i hi).isClosed.isCompact)
    (fun i => isOneDimensional_of_isSphereLike (hK' i)) (hpure.neBot_link h hρ)

/-- **The link condition, nonnegative curvature** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Theorem 4.2.14 (1)): let `P` be a locally finite polyhedral space in which
every point belongs to a two-dimensional cell. Then `P` has curvature at least `0` if and only if
the link of every vertex is a circle of length at most `2π` or a segment of length at most `π`. -/
theorem curvatureGE_zero_iff_circle_or_segment [MetricSpace P] (h : C.IsPolyhedral 0 H)
    (hC : C.IsGlued) (hdim : ∀ t, Module.finrank ℝ (E t) ≤ 2) (hpure : IsPureTwoDimensional C)
    (hfin : ∀ x, {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite) :
    CurvatureGE 0 P ↔ ∀ x, IsVertex C x →
      (∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ 2 * π ∧
          Nonempty (C.Link (fun t => ConeCharts.euclidean (E t)) x ≃ᵢ AddCircle ℓ)) ∨
        ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ π ∧
          Nonempty (C.Link (fun t => ConeCharts.euclidean (E t)) x ≃ᵢ Icc (0 : ℝ) ℓ) :=
  (curvatureGE_zero_iff_isVertex h hC (.of_finite h hfin _)).trans (forall_congr' fun x =>
    imp_congr_right fun _ => isCBBSpace_kCone_link_iff h hdim hpure (hfin x))

end Surfaces

end TopComb.CurvatureOfGluings
