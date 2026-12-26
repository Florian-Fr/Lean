module

public import TopComb.HadamardSpaces.CenterContinuity
public import TopComb.HadamardSpaces.Projection
public import TopComb.HadamardSpaces.Rays

/-!
# Hadamard spaces: convex functions, projections and rays

A Hadamard space is a complete CAT(0) space, `[CompleteSpace X] [IsCATZeroSpace X]`. This module
imports the following results; completeness is assumed only where it is used, and local compactness
nowhere.

* **Convex functions** (`ConvexFunctions`): `IsGeodConvexFun m f` for real functions on metric
  spaces; convexity along all geodesics of constant speed (`isGeodConvexFun_iff_convexOn`), the
  midpoint criterion (`isGeodConvexFun_iff_midpoint`), sublevel sets, and the unique minimum point
  of a strongly convex function (`IsGeodConvexFun.existsUnique_isMinOn`).
* **Distance functions** (`DistanceFunctions`): the distances from points and from convex sets, the
  distance between two geodesics and the displacement function of an isometry are convex. CAT(0)
  spaces are characterized by the squares of the distances from points
  (`isCATZeroSpace_iff_dist_sq`).
* **Projections** (`Projection`): `nearestPoint C x` for complete convex sets `C`.
* **Centers** (`CenterContinuity`): barycenters depend continuously on points and weights, and
  circumcenters depend continuously on the set.
* **Rays** (`Rays`): from every point there is exactly one ray asymptotic to a given ray
  (`existsUnique_ray`); the ideal boundary `IdealBoundary X`.

The example at the end: the ideal boundary of the real line has two points.

Existence of projections and circumcenters is in `TopComb.LengthSpaces.Hadamard`, parallel lines and
flat strips are in `TopComb.FlatStrips`. The main source is D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry* (2001), Section 9.2.
-/

@[expose] public section

open Set
open scoped NNReal

namespace TopComb.HadamardSpaces

theorem isometry_rayRight : Isometry fun t : ℝ≥0 => (t : ℝ) := NNReal.isometry_coe

theorem isometry_rayLeft : Isometry fun t : ℝ≥0 => -(t : ℝ) :=
  (IsometryEquiv.neg ℝ).isometry.comp NNReal.isometry_coe

/-- **Example**: the ideal boundary of the real line consists of two different points, the ends of
the rays `t ↦ t` and `t ↦ -t`. -/
theorem idealBoundary_real : rayEnd isometry_rayRight ≠ rayEnd isometry_rayLeft ∧
    ∀ ξ : IdealBoundary ℝ, ξ = rayEnd isometry_rayRight ∨ ξ = rayEnd isometry_rayLeft := by
  constructor
  · rw [Ne, rayEnd_eq_iff]
    rintro ⟨C, hC⟩
    have h := hC (|C| + 1).toNNReal
    beta_reduce at h
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, sub_neg_eq_add,
      abs_of_pos (by positivity)] at h
    linarith [le_abs_self C, abs_nonneg C]
  · intro ξ
    -- the ray `γ` from `0` to `ξ` has `γ t = t` or `γ t = -t`, with the sign of `γ 1`
    set γ := idealRay (0 : ℝ) ξ with hγ
    have hi : Isometry γ := isometry_idealRay 0 ξ
    have h0 (t : ℝ≥0) : |γ t| = t := by
      have := hi.dist_eq t 0
      have h00 : γ 0 = 0 := idealRay_zero 0 ξ
      rwa [h00, Real.dist_eq, sub_zero, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
        abs_of_nonneg (NNReal.coe_nonneg t)] at this
    have h1 (t : ℝ≥0) : |γ t - γ 1| = |(t : ℝ) - 1| := by
      have := hi.dist_eq t 1
      rwa [Real.dist_eq, NNReal.dist_eq, NNReal.coe_one] at this
    have h2 : |γ 1| = 1 := h0 1
    have he : rayEnd hi = ξ := rayEnd_idealRay 0 ξ
    rcases (abs_eq zero_le_one).1 h2 with h | h
    · refine .inl (he ▸ (rayEnd_eq_iff _ _).2 ⟨0, fun t => ?_⟩)
      have e1 := h0 t
      have e2 := h1 t
      rw [h] at e2
      rw [show γ t = t from ?_, dist_self]
      rcases abs_choice (γ t) with e | e <;> rw [e] at e1
      · exact e1
      · have ht := t.2
        rcases abs_cases (γ t - 1) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
        rcases abs_cases ((t : ℝ) - 1) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
        rw [e3, e4] at e2 <;> linarith
    · refine .inr (he ▸ (rayEnd_eq_iff _ _).2 ⟨0, fun t => ?_⟩)
      have e1 := h0 t
      have e2 := h1 t
      rw [h] at e2
      rw [show γ t = -t from ?_, dist_self]
      rcases abs_choice (γ t) with e | e <;> rw [e] at e1
      · have ht := t.2
        rcases abs_cases (γ t - -1) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
        rcases abs_cases ((t : ℝ) - 1) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
        rw [e3, e4] at e2 <;> linarith
      · linarith

end TopComb.HadamardSpaces
