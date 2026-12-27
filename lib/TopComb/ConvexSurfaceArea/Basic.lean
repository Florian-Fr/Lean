module

public import TopComb.Polytope.Surjective
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Surface area of convex sets: monotonicity, finiteness, positivity

Let `E` be a Euclidean space of dimension `d`. The surface area of a set `C` in `E` is the
`(d - 1)`-dimensional Euclidean Hausdorff measure `μHE[d - 1]` of its frontier. Mathlib normalizes
this measure so that a unit cube of dimension `d - 1` has measure one. For `d = 2` it is the
one-dimensional Hausdorff measure `μH[1]`, so the surface area is the length of the boundary curve,
the perimeter (`surfaceArea_eq_hausdorffMeasure_one`).

The values lie in `[0, ∞]`. The surface area of a bounded convex set is finite, and its real value
is `(surfaceArea C).toReal`.

## Main results

* `surfaceArea_mono`: a convex set contained in a bounded set has at most the same surface area. The
  nearest point projection onto a closed convex set `C` does not increase distances, and it maps the
  frontier of every bounded set that contains `C` onto the frontier of `C`
  (`frontier_subset_nearestPt_image`).
* `surfaceArea_ne_top`, `surfaceArea_pos`: the surface area of a bounded convex set is finite, and
  it is positive if the set has an interior point and `E ≠ 0`.
* `surfaceArea_homothety_image`, `surfaceArea_smul`, `surfaceArea_image_isometryEquiv`,
  `surfaceArea_vadd`: homotheties, dilations, isometries and translations.
* `surfaceArea_closedBall`: the surface area of a ball.

## References

* A. Akopyan, S. Avvakumov, R. Karasev, *Convex fair partitions into an arbitrary number of pieces*,
  Advances in Mathematics (2026), arXiv:1804.03057, where perimeter and surface area are the main
  examples of continuous functions of a convex body.
-/

@[expose] public section

open Bornology Filter Metric Module MeasureTheory Measure Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace TopComb.ConvexSurfaceArea

open Polytope

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The variational inequality determines the nearest point of a closed convex set. -/
theorem nearestPt_eq_of_inner_le_zero [CompleteSpace E] {C : Set E} (hcl : IsClosed C)
    (hC : Convex ℝ C) {x y : E} (hy : y ∈ C) (h : ∀ w ∈ C, ⟪x - y, w - y⟫ ≤ 0) :
    nearestPt C x = y := by
  set b := nearestPt C x
  have h1 : ⟪x - b, y - b⟫ ≤ 0 := inner_sub_nearestPt_le_zero ⟨y, hy⟩ hcl hC x hy
  have h2 : ⟪x - y, b - y⟫ ≤ 0 := h b (nearestPt_mem ⟨y, hy⟩ hcl hC x)
  have h3 : ⟪b - y, b - y⟫ = ⟪x - y, b - y⟫ + ⟪x - b, y - b⟫ := by
    rw [← neg_sub b y, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
    congr 1
    abel
  have h4 : ⟪b - y, b - y⟫ ≤ 0 := by linarith
  exact sub_eq_zero.1 (real_inner_self_nonpos.1 h4)

/-- All points of the ray from the nearest point `y` of `x` through `x` have the nearest point
`y`. -/
theorem nearestPt_ray [CompleteSpace E] {C : Set E} (hne : C.Nonempty) (hcl : IsClosed C)
    (hC : Convex ℝ C) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    nearestPt C (nearestPt C x + t • (x - nearestPt C x)) = nearestPt C x := by
  refine nearestPt_eq_of_inner_le_zero hcl hC (nearestPt_mem hne hcl hC x) fun w hw ↦ ?_
  rw [add_sub_cancel_left, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos ht (inner_sub_nearestPt_le_zero hne hcl hC x hw)

/-- A connected set that meets a set `D` and its complement meets the frontier of `D`. -/
theorem inter_frontier_nonempty_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {R D : Set X} (hR : IsPreconnected R)
    (h1 : (R ∩ closure D).Nonempty) (h2 : (R \ closure D).Nonempty) :
    (R ∩ frontier D).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at h
  have h3 (x : X) (hx : x ∈ R) (hD : x ∈ closure D) : x ∈ interior D := by
    by_contra h4
    exact h x ⟨hx, hD, h4⟩
  obtain ⟨x, hx, hxD⟩ := h1
  obtain ⟨z, -, hz, hz'⟩ := hR (interior D) (closure D)ᶜ isOpen_interior
    isClosed_closure.isOpen_compl
    (fun y hy ↦ (em (y ∈ closure D)).imp (h3 y hy) id) ⟨x, hx, h3 x hx hxD⟩ h2
  exact hz' (interior_subset_closure hz)

/-- If `C` is closed and convex and `D` is a bounded set that contains `C`, then the nearest point
projection onto `C` maps the frontier of `D` onto a set that contains the frontier of `C`. -/
theorem frontier_subset_nearestPt_image [FiniteDimensional ℝ E] {C D : Set E} (hcl : IsClosed C)
    (hC : Convex ℝ C) (hD : IsBounded D) (h : C ⊆ D) :
    frontier C ⊆ nearestPt C '' frontier D := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  have hcont := continuous_nearestPt hne hcl hC
  have hcomp : IsClosed (nearestPt C '' frontier D) :=
    ((isCompact_of_isClosed_isBounded isClosed_frontier
      (hD.closure.subset frontier_subset_closure)).image hcont).isClosed
  -- the projections of the points outside `C` are images of points of the frontier of `D`
  have key : ∀ x ∉ C, nearestPt C x ∈ nearestPt C '' frontier D := fun x hx ↦ by
    set y := nearestPt C x
    have hy : y ∈ C := nearestPt_mem hne hcl hC x
    have hxy : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hx (h ▸ hy))
    set r : ℝ → E := fun t ↦ y + t • (x - y)
    have hR : IsPreconnected (r '' Ici 0) := isPreconnected_Ici.image _ (by fun_prop)
    obtain ⟨_, ⟨t, ht, rfl⟩, hf⟩ := inter_frontier_nonempty_of_isPreconnected (D := D) hR
      ⟨y, ⟨0, by simp, by simp [r]⟩, subset_closure (h hy)⟩ (by
        obtain ⟨M, hM⟩ := hD.closure.subset_closedBall y
        refine ⟨r ((|M| + 1) / ‖x - y‖), ⟨_, by simp only [mem_Ici]; positivity, rfl⟩, fun hr ↦ ?_⟩
        have h1 := hM hr
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), div_mul_cancel₀ _ hxy.ne'] at h1
        linarith [le_abs_self M])
    exact ⟨_, hf, nearestPt_ray hne hcl hC x ht⟩
  intro p hp
  have h1 : p ∈ closure Cᶜ := by
    rw [frontier_eq_closure_inter_closure] at hp
    exact hp.2
  have h2 : nearestPt C p = p :=
    nearestPt_eq_of_inner_le_zero hcl hC (hcl.frontier_subset hp) (by simp)
  rw [← h2, ← hcomp.closure_eq]
  exact map_mem_closure hcont h1 key

/-- In finite dimension a convex set and its closure have the same frontier. -/
theorem frontier_closure_of_convex [FiniteDimensional ℝ E] {C : Set E} (hC : Convex ℝ C) :
    frontier (closure C) = frontier C := by
  suffices h : interior (closure C) = interior C by rw [frontier, frontier, closure_closure, h]
  rcases (interior C).eq_empty_or_nonempty with h | h
  · rw [h, ← not_nonempty_iff_eq_empty, hC.closure.interior_nonempty_iff_affineSpan_eq_top]
    intro h1
    rw [← not_nonempty_iff_eq_empty, hC.interior_nonempty_iff_affineSpan_eq_top] at h
    refine h (top_le_iff.1 (h1.symm.le.trans (affineSpan_le.2 ?_)))
    exact closure_minimal (subset_affineSpan ℝ C) (AffineSubspace.isClosed_of_finiteDimensional _)
  · exact hC.interior_closure_eq_interior_of_nonempty_interior h

end Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The **surface area** of a set `C` in a Euclidean space of dimension `d`: the
`(d - 1)`-dimensional Hausdorff measure of its frontier, normalized so that a unit cube of dimension
`d - 1` has measure one. For `d = 2` it is the perimeter. -/
noncomputable def surfaceArea (C : Set E) : ℝ≥0∞ := μHE[finrank ℝ E - 1] (frontier C)

/-- In dimension two the surface area is the one-dimensional Hausdorff measure of the frontier. -/
theorem surfaceArea_eq_hausdorffMeasure_one (h : finrank ℝ E = 2) (C : Set E) :
    surfaceArea C = μH[1] (frontier C) := by
  rw [surfaceArea, h, ← euclideanHausdorffMeasure_one]

@[simp]
theorem surfaceArea_empty : surfaceArea (∅ : Set E) = 0 := by simp [surfaceArea]

/-- Isometries preserve the surface area. -/
theorem surfaceArea_image_isometryEquiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (e : E ≃ᵃⁱ[ℝ] F) (C : Set E) :
    surfaceArea (e '' C) = surfaceArea C := by
  have h := e.toHomeomorph.image_frontier C
  rw [AffineIsometryEquiv.coe_toHomeomorph] at h
  rw [surfaceArea, ← h, e.isometry.euclideanHausdorffMeasure_image, surfaceArea,
    e.linearIsometryEquiv.toLinearEquiv.finrank_eq]

/-- Translations preserve the surface area. -/
@[simp]
theorem surfaceArea_vadd (v : E) (C : Set E) : surfaceArea (v +ᵥ C) = surfaceArea C :=
  surfaceArea_image_isometryEquiv (AffineIsometryEquiv.constVAdd ℝ E v) C

/-- A homothety of ratio `c ≠ 0` multiplies the surface area by `|c| ^ (d - 1)`. -/
theorem surfaceArea_homothety_image (a : E) {c : ℝ} (hc : c ≠ 0) (C : Set E) :
    surfaceArea (AffineMap.homothety a c '' C) = ‖c‖ₑ ^ (finrank ℝ E - 1) * surfaceArea C := by
  have h : AffineMap.homothety a c '' frontier C = frontier (AffineMap.homothety a c '' C) :=
    Homeomorph.image_frontier
      { (AffineEquiv.homothetyUnitsMulHom a (Units.mk0 c hc)).toEquiv with
        continuous_toFun := AffineMap.homothety_continuous a c
        continuous_invFun := AffineMap.homothety_continuous a c⁻¹ } C
  rw [surfaceArea, ← h, euclideanHausdorffMeasure_homothety_image _ _ hc, surfaceArea,
    ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow, eNorm_eq_nnNorm]

/-- A dilation by the factor `c ≠ 0` multiplies the surface area by `|c| ^ (d - 1)`. -/
theorem surfaceArea_smul {c : ℝ} (hc : c ≠ 0) (C : Set E) :
    surfaceArea (c • C) = ‖c‖ₑ ^ (finrank ℝ E - 1) * surfaceArea C := by
  rw [← surfaceArea_homothety_image 0 hc]
  congr 1
  ext x
  simp [AffineMap.homothety_apply, mem_smul_set]

/-- The surface area of a ball in dimension `d` is `d ω_d r ^ (d - 1)`, where `ω_d` is the volume of
the unit ball. -/
theorem surfaceArea_closedBall [FiniteDimensional ℝ E] (a : E) {r : ℝ} (hr : 0 < r) :
    surfaceArea (closedBall a r) =
      finrank ℝ E * volume (ball (0 : E) 1) * ENNReal.ofReal r ^ (finrank ℝ E - 1) := by
  rw [surfaceArea, frontier_closedBall a hr.ne', TauCeti.euclideanHausdorffMeasure_sphere a hr]

variable [FiniteDimensional ℝ E] {C D : Set E}

/-- A convex set and its closure have the same surface area. -/
theorem surfaceArea_closure (hC : Convex ℝ C) : surfaceArea (closure C) = surfaceArea C := by
  rw [surfaceArea, frontier_closure_of_convex hC, surfaceArea]

/-- **Monotonicity of the surface area.** If a convex set `C` is contained in a bounded set `D`,
then the surface area of `C` is at most that of `D`. -/
theorem surfaceArea_mono (hC : Convex ℝ C) (hD : IsBounded D) (h : C ⊆ D) :
    surfaceArea C ≤ surfaceArea D := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  rw [← surfaceArea_closure hC]
  refine (measure_mono (frontier_subset_nearestPt_image isClosed_closure hC.closure hD.closure
    (closure_mono h))).trans ?_
  refine (((lipschitzWith_nearestPt hne.closure isClosed_closure hC.closure).lipschitzOnWith
    ).euclideanHausdorffMeasure_image_le _).trans ?_
  rw [ENNReal.coe_one, one_pow, one_mul]
  exact measure_mono frontier_closure_subset

/-- The surface area of a bounded convex set is finite. -/
theorem surfaceArea_lt_top (hC : Convex ℝ C) (hb : IsBounded C) : surfaceArea C < ∞ := by
  obtain ⟨r, hr, h⟩ := hb.subset_closedBall_lt 0 0
  refine (surfaceArea_mono hC isBounded_closedBall h).trans_lt ?_
  rw [surfaceArea_closedBall 0 hr]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) measure_ball_lt_top) (by finiteness)

theorem surfaceArea_ne_top (hC : Convex ℝ C) (hb : IsBounded C) : surfaceArea C ≠ ∞ :=
  (surfaceArea_lt_top hC hb).ne

/-- The surface area of a bounded set with an interior point is positive. -/
theorem surfaceArea_pos [Nontrivial E] (hb : IsBounded C) (hi : (interior C).Nonempty) :
    0 < surfaceArea C := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 ha)
  refine lt_of_lt_of_le ?_ (surfaceArea_mono (convex_closedBall a r) hb h)
  rw [surfaceArea_closedBall a hr]
  have h1 : (finrank ℝ E : ℝ≥0∞) ≠ 0 := by simpa using finrank_pos.ne'
  exact ENNReal.mul_pos (mul_ne_zero h1 (measure_ball_pos _ _ one_pos).ne')
    (pow_ne_zero _ (ENNReal.ofReal_pos.2 hr).ne')

/-- The real surface area is monotone. -/
theorem toReal_surfaceArea_mono (hC : Convex ℝ C) (hD : Convex ℝ D) (hb : IsBounded D)
    (h : C ⊆ D) : (surfaceArea C).toReal ≤ (surfaceArea D).toReal :=
  ENNReal.toReal_mono (surfaceArea_ne_top hD hb) (surfaceArea_mono hC hb h)

/-- The real surface area of a bounded convex set with an interior point is positive. -/
theorem toReal_surfaceArea_pos [Nontrivial E] (hC : Convex ℝ C) (hb : IsBounded C)
    (hi : (interior C).Nonempty) : 0 < (surfaceArea C).toReal :=
  ENNReal.toReal_pos (surfaceArea_pos hb hi).ne' (surfaceArea_ne_top hC hb)

end TopComb.ConvexSurfaceArea
