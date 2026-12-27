module

public import TopComb.ConvexSurfaceArea.Basic
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Continuity of the surface area in the Hausdorff distance

Let `C` be a convex set in a Euclidean space `E` that contains the closed ball of radius `r > 0`
about `a`, and let `D` be a closed convex set at Hausdorff distance at most `δ < r` from `C`. Then
`D` lies between the images of `C` under the homotheties with centre `a` and ratios `1 - δ / r` and
`1 + δ / r`. The surface area is monotone and homogeneous of degree `d - 1`, so

`(1 - δ / r) ^ (d - 1) * surfaceArea C ≤ surfaceArea D ≤ (1 + δ / r) ^ (d - 1) * surfaceArea C`.

Consequently the surface area is a continuous function of a convex body with an interior point. The
condition on the interior is needed: the rectangles `[0, 1] × [0, ε]` in the plane have
perimeter `2 + 2 ε` and converge to a segment, whose frontier has length `1`.

## Main results

* `homothety_image_subset_of_dist_le`, `subset_homothety_image_of_dist_le`: the two inclusions.
* `mul_surfaceArea_le_of_hausdorffDist_le`, `surfaceArea_le_mul_of_hausdorffDist_le`: the estimate.
* `tendsto_surfaceArea`: convergence of the surface areas for sets that converge along a filter, for
  instance for a sequence of compact convex sets.
* `continuousAt_surfaceArea_convexBody`, `continuousOn_surfaceArea_convexBody`: continuity on
  Mathlib's metric space `ConvexBody E`, whose distance is the Hausdorff distance.
* `continuousOn_surfaceArea_nonemptyCompacts`: continuity on the convex sets with an interior point
  in the space `NonemptyCompacts E`.

Each of the continuity statements has a version with real values, with `toReal` in its name.

## References

* A. Akopyan, S. Avvakumov, R. Karasev, *Convex fair partitions into an arbitrary number of pieces*,
  Advances in Mathematics (2026), arXiv:1804.03057.
-/

@[expose] public section

open Bornology Filter Metric Module MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace TopComb.ConvexSurfaceArea

open Polytope

section Homothety

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A C D : Set E} {a : E}
  {r δ : ℝ}

/-- Cancellation of a ball: if `D` is closed and convex and every point at distance at most `δ` from
`A` is at distance at most `δ` from a point of `D`, then `A ⊆ D`. -/
theorem subset_of_forall_dist_le [CompleteSpace E] (hcl : IsClosed D) (hD : Convex ℝ D)
    (hδ : 0 ≤ δ) (h : ∀ x ∈ A, ∀ v : E, ‖v‖ ≤ δ → ∃ y ∈ D, dist (x + v) y ≤ δ) : A ⊆ D := by
  intro x hx
  obtain ⟨y₀, hy₀, -⟩ := h x hx 0 (by simpa using hδ)
  set p := nearestPt D x
  have hp : p ∈ D := nearestPt_mem ⟨y₀, hy₀⟩ hcl hD x
  by_contra hxD
  have hn : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hxD (h ▸ hp))
  -- move `x` away from `D` by the distance `δ`
  set u : E := ‖x - p‖⁻¹ • (x - p)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  obtain ⟨y, hy, hd⟩ := h x hx (δ • u) (by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hδ])
  have h1 : ⟪x - p, u⟫ = ‖x - p‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have h2 : ⟪y - p, u⟫ ≤ 0 := by
    rw [real_inner_smul_right, real_inner_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (inner_sub_nearestPt_le_zero ⟨y₀, hy₀⟩ hcl hD x hy)
  have h3 : ⟪x + δ • u - y, u⟫ = ‖x - p‖ + δ - ⟪y - p, u⟫ := by
    rw [show x + δ • u - y = (x - p) + δ • u - (y - p) by abel, inner_sub_left, inner_add_left, h1,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have h4 := real_inner_le_norm (x + δ • u - y) u
  rw [hu, mul_one, ← dist_eq_norm] at h4
  linarith

/-- Let `C` be convex and contain the closed ball of radius `r` about `a`. If every point of `C` is
at distance at most `δ ≤ r` from the closed convex set `D`, then the image of `C` under the
homothety with centre `a` and ratio `1 - δ / r` lies in `D`. -/
theorem homothety_image_subset_of_dist_le [CompleteSpace E] (hC : Convex ℝ C) (hr : 0 < r)
    (ha : closedBall a r ⊆ C) (hcl : IsClosed D) (hD : Convex ℝ D) (hδ : 0 ≤ δ) (hδr : δ ≤ r)
    (h : ∀ x ∈ C, ∃ y ∈ D, dist x y ≤ δ) : AffineMap.homothety a (1 - δ / r) '' C ⊆ D := by
  refine subset_of_forall_dist_le hcl hD hδ ?_
  rintro _ ⟨x, hx, rfl⟩ v hv
  refine h _ ?_
  have h1 : a + (r / δ) • v ∈ C := by
    refine ha ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    calc r / δ * ‖v‖ ≤ r / δ * δ := by gcongr
      _ ≤ r := by
        rcases hδ.eq_or_lt with rfl | hδ'
        · simpa using hr.le
        · rw [div_mul_cancel₀ _ hδ'.ne']
  have h2 : (δ / r) • (r / δ) • v = v := by
    rcases hδ.eq_or_lt with rfl | hδ'
    · rw [norm_le_zero_iff.1 hv, smul_zero, smul_zero]
    · rw [smul_smul, div_mul_div_cancel₀ hr.ne', div_self hδ'.ne', one_smul]
  have h3 := hC hx h1 (sub_nonneg.2 ((div_le_one hr).2 hδr)) (by positivity : 0 ≤ δ / r)
    (sub_add_cancel _ _)
  convert h3 using 1
  rw [smul_add, h2, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  module

/-- Let `C` be convex and contain the closed ball of radius `r` about `a`. If every point of `D` is
at distance at most `δ` from `C`, then `D` lies in the image of `C` under the homothety with
centre `a` and ratio `1 + δ / r`. -/
theorem subset_homothety_image_of_dist_le (hC : Convex ℝ C) (hr : 0 < r)
    (ha : closedBall a r ⊆ C) (hδ : 0 ≤ δ) (h : ∀ y ∈ D, ∃ x ∈ C, dist y x ≤ δ) :
    D ⊆ AffineMap.homothety a (1 + δ / r) '' C := by
  intro y hy
  obtain ⟨x, hx, hd⟩ := h y hy
  rcases hδ.eq_or_lt with rfl | hδ'
  · exact ⟨x, hx, by simp [dist_le_zero.1 hd]⟩
  have h1 : a + (r / δ) • (y - x) ∈ C := by
    refine ha ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
    calc r / δ * dist y x ≤ r / δ * δ := by gcongr
      _ = r := div_mul_cancel₀ _ hδ'.ne'
  refine ⟨_, hC hx h1 (a := r / (r + δ)) (b := δ / (r + δ)) (by positivity) (by positivity)
    (by field_simp), ?_⟩
  rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  match_scalars <;> field_simp <;> ring

end Homothety

section Distance

variable {X : Type*} [PseudoMetricSpace X]

/-- For nonempty compact sets, a bound for the Hausdorff distance bounds the distance from each
point of the first set to some point of the second. -/
theorem exists_dist_le_of_hausdorffDist_le {s t : Set X} (hs : IsBounded s) (ht : IsCompact t)
    (hne : t.Nonempty) {δ : ℝ} (h : hausdorffDist s t ≤ δ) {x : X} (hx : x ∈ s) :
    ∃ y ∈ t, dist x y ≤ δ := by
  obtain ⟨y, hy, hd⟩ := ht.exists_infDist_eq_dist hne x
  exact ⟨y, hy, hd ▸ (infDist_le_hausdorffDist_of_mem hx
    (hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨x, hx⟩ hne hs ht.isBounded)).trans h⟩

end Distance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {C D : Set E} {a : E} {r δ : ℝ}

/-- **Upper estimate.** If the convex body `C` contains a ball of radius `r` and `D` is a convex
body at Hausdorff distance at most `δ` from `C`, then the surface area of `D` is at most
`(1 + δ / r) ^ (d - 1)` times that of `C`. -/
theorem surfaceArea_le_mul_of_hausdorffDist_le (hC : Convex ℝ C) (hCc : IsCompact C) (hr : 0 < r)
    (ha : closedBall a r ⊆ C) (hD : Convex ℝ D) (hDb : IsBounded D) (hδ : hausdorffDist D C ≤ δ) :
    surfaceArea D ≤ ENNReal.ofReal (1 + δ / r) ^ (finrank ℝ E - 1) * surfaceArea C := by
  have hδ0 : 0 ≤ δ := hausdorffDist_nonneg.trans hδ
  have h0 : 0 < 1 + δ / r := by positivity
  have h1 := subset_homothety_image_of_dist_le hC hr ha hδ0 fun y hy ↦
    exists_dist_le_of_hausdorffDist_le hDb hCc (⟨a, ha (mem_closedBall_self hr.le)⟩) hδ hy
  refine (surfaceArea_mono hD ?_ h1).trans_eq ?_
  · exact (hCc.image (AffineMap.homothety_continuous a _)).isBounded
  · rw [surfaceArea_homothety_image a h0.ne', Real.eNorm_eq_ofReal h0.le]

/-- **Lower estimate.** If the convex body `C` contains a ball of radius `r` and `D` is a convex
body at Hausdorff distance at most `δ < r` from `C`, then the surface area of `D` is at least
`(1 - δ / r) ^ (d - 1)` times that of `C`. -/
theorem mul_surfaceArea_le_of_hausdorffDist_le (hC : Convex ℝ C) (hCb : IsBounded C) (hr : 0 < r)
    (ha : closedBall a r ⊆ C) (hD : Convex ℝ D) (hDc : IsCompact D) (hne : D.Nonempty)
    (hδ : hausdorffDist D C ≤ δ) (hδr : δ < r) :
    ENNReal.ofReal (1 - δ / r) ^ (finrank ℝ E - 1) * surfaceArea C ≤ surfaceArea D := by
  have hδ0 : 0 ≤ δ := hausdorffDist_nonneg.trans hδ
  have h0 : 0 < 1 - δ / r := sub_pos.2 ((div_lt_one hr).2 hδr)
  have h1 := homothety_image_subset_of_dist_le hC hr ha hDc.isClosed hD hδ0 hδr.le fun x hx ↦
    exists_dist_le_of_hausdorffDist_le hCb hDc hne (hausdorffDist_comm.trans_le hδ) hx
  rw [← Real.eNorm_eq_ofReal h0.le, ← surfaceArea_homothety_image a h0.ne']
  exact surfaceArea_mono (hC.affine_image _) hDc.isBounded h1

/-- **Continuity of the surface area.** Let `C` be a compact convex set with an interior point. If
the nonempty compact convex sets `D i` converge to `C` in the Hausdorff distance along a filter,
for instance for a sequence `D`, then their surface areas converge to that of `C`. -/
theorem tendsto_surfaceArea {ι : Type*} {l : Filter ι} {D : ι → Set E} (hC : Convex ℝ C)
    (hCc : IsCompact C) (hi : (interior C).Nonempty)
    (hD : ∀ᶠ i in l, Convex ℝ (D i) ∧ IsCompact (D i) ∧ (D i).Nonempty)
    (h : Tendsto (fun i ↦ hausdorffDist (D i) C) l (𝓝 0)) :
    Tendsto (fun i ↦ surfaceArea (D i)) l (𝓝 (surfaceArea C)) := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨r, hr, har⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 ha)
  have hfin := surfaceArea_ne_top hC hCc.isBounded
  have key (f : ℝ → ℝ) (hf : Continuous f) (h0 : f 0 = 1) :
      Tendsto (fun i ↦ ENNReal.ofReal (f (hausdorffDist (D i) C)) ^ (finrank ℝ E - 1) *
        surfaceArea C) l (𝓝 (surfaceArea C)) := by
    have h1 : Tendsto (fun i ↦ ENNReal.ofReal (f (hausdorffDist (D i) C))) l (𝓝 1) := by
      simpa [h0] using ENNReal.tendsto_ofReal ((hf.tendsto 0).comp h)
    simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.pow (n := finrank ℝ E - 1) h1)
      (.inr hfin)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (key (fun t ↦ 1 - t / r) (by fun_prop) (by simp))
    (key (fun t ↦ 1 + t / r) (by fun_prop) (by simp)) ?_ ?_
  · filter_upwards [hD, h.eventually_lt_const hr] with i hi hlt
    exact mul_surfaceArea_le_of_hausdorffDist_le hC hCc.isBounded hr har hi.1 hi.2.1 hi.2.2
      le_rfl hlt
  · filter_upwards [hD] with i hi
    exact surfaceArea_le_mul_of_hausdorffDist_le hC hCc hr har hi.1 hi.2.1.isBounded le_rfl

/-- The version of `tendsto_surfaceArea` for the real surface areas. -/
theorem tendsto_toReal_surfaceArea {ι : Type*} {l : Filter ι} {D : ι → Set E} (hC : Convex ℝ C)
    (hCc : IsCompact C) (hi : (interior C).Nonempty)
    (hD : ∀ᶠ i in l, Convex ℝ (D i) ∧ IsCompact (D i) ∧ (D i).Nonempty)
    (h : Tendsto (fun i ↦ hausdorffDist (D i) C) l (𝓝 0)) :
    Tendsto (fun i ↦ (surfaceArea (D i)).toReal) l (𝓝 (surfaceArea C).toReal) :=
  (ENNReal.tendsto_toReal (surfaceArea_ne_top hC hCc.isBounded)).comp
    (tendsto_surfaceArea hC hCc hi hD h)

section ConvexBody

/-- The surface area is continuous at every convex body with an interior point. The distance of
`ConvexBody E` is the Hausdorff distance. -/
theorem continuousAt_surfaceArea_convexBody {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) :
    ContinuousAt (fun L : ConvexBody E ↦ surfaceArea (L : Set E)) K :=
  tendsto_surfaceArea K.convex K.isCompact hK
    (.of_forall fun L ↦ ⟨L.convex, L.isCompact, L.nonempty⟩)
    (tendsto_iff_dist_tendsto_zero.1 tendsto_id)

/-- The real surface area is continuous at every convex body with an interior point. -/
theorem continuousAt_toReal_surfaceArea_convexBody {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) :
    ContinuousAt (fun L : ConvexBody E ↦ (surfaceArea (L : Set E)).toReal) K :=
  (ENNReal.tendsto_toReal (surfaceArea_ne_top K.convex K.isBounded)).comp
    (continuousAt_surfaceArea_convexBody hK)

/-- The surface area is continuous on the convex bodies with an interior point. -/
theorem continuousOn_surfaceArea_convexBody :
    ContinuousOn (fun K : ConvexBody E ↦ surfaceArea (K : Set E))
      {K | (interior (K : Set E)).Nonempty} :=
  fun _ hK ↦ (continuousAt_surfaceArea_convexBody hK).continuousWithinAt

/-- **The surface area is a continuous real function of a convex body with an interior point.** The
distance of `ConvexBody E` is the Hausdorff distance. -/
theorem continuousOn_toReal_surfaceArea_convexBody :
    ContinuousOn (fun K : ConvexBody E ↦ (surfaceArea (K : Set E)).toReal)
      {K | (interior (K : Set E)).Nonempty} :=
  fun _ hK ↦ (continuousAt_toReal_surfaceArea_convexBody hK).continuousWithinAt

omit [MeasurableSpace E] [BorelSpace E] in
/-- The convex bodies with an interior point form an open subset of `ConvexBody E`. -/
theorem isOpen_setOf_interior_nonempty :
    IsOpen {K : ConvexBody E | (interior (K : Set E)).Nonempty} := by
  refine Metric.isOpen_iff.2 fun K ⟨a, ha⟩ ↦ ?_
  obtain ⟨r, hr, har⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 ha)
  refine ⟨r, hr, fun L hL ↦ ?_⟩
  have h0 : 0 < 1 - dist L K / r := sub_pos.2 ((div_lt_one hr).2 hL)
  have h1 := homothety_image_subset_of_dist_le K.convex hr har L.isClosed L.convex dist_nonneg
    (le_of_lt hL) fun x hx ↦ exists_dist_le_of_hausdorffDist_le K.isBounded L.isCompact L.nonempty
      (dist_comm K L).le hx
  exact ((show (interior (K : Set E)).Nonempty from ⟨a, ha⟩).image _).mono
    (((AffineMap.homothety_isOpenMap a _ h0.ne').image_interior_subset _).trans (interior_mono h1))

end ConvexBody

section NonemptyCompacts

/-- The surface area is continuous, for the Hausdorff distance, on the compact convex sets with an
interior point. -/
theorem continuousOn_surfaceArea_nonemptyCompacts :
    ContinuousOn (fun K : NonemptyCompacts E ↦ surfaceArea (K : Set E))
      {K | Convex ℝ (K : Set E) ∧ (interior (K : Set E)).Nonempty} :=
  fun K hK ↦ tendsto_surfaceArea hK.1 K.isCompact hK.2
    (eventually_mem_nhdsWithin.mono fun L hL ↦ ⟨hL.1, L.isCompact, L.nonempty⟩)
    ((tendsto_iff_dist_tendsto_zero.1 tendsto_id).mono_left nhdsWithin_le_nhds)

/-- The real surface area is continuous, for the Hausdorff distance, on the compact convex sets with
an interior point. -/
theorem continuousOn_toReal_surfaceArea_nonemptyCompacts :
    ContinuousOn (fun K : NonemptyCompacts E ↦ (surfaceArea (K : Set E)).toReal)
      {K | Convex ℝ (K : Set E) ∧ (interior (K : Set E)).Nonempty} :=
  fun K hK ↦ (ENNReal.tendsto_toReal (surfaceArea_ne_top hK.1 K.isCompact.isBounded)).comp
    (continuousOn_surfaceArea_nonemptyCompacts K hK)

end NonemptyCompacts

end TopComb.ConvexSurfaceArea
