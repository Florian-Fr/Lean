module

public import TopComb.LengthSpaces.CurvatureBounds
public import TopComb.MetricConvergence.ScaledSpace
public import TauCeti.Topology.MetricSpace.Length

/-!
# Lengths, geodesics and curvature bounds in scaled spaces

Let `c ≠ 0`. In the scaled space `cX` (`ScaledSpace c X`) the length of a curve is multiplied by
`|c|`. If `X` is a length space or a geodesic space, then so is `cX`, and a curvature bound `κ` for
`X` is the bound `κ / c²` for `cX`.

## Main results

* `eVariationOn_toScaled_comp`: the length of a curve in `cX`.
* `isGeodesicSegment_toScaled_comp_iff`: `X` and `cX` have the same geodesic segments, parametrized
  proportionally to arc length on `[0, 1]`.
* Instances: `cX` is a length space or a geodesic space if `X` is.
* `isCATSpace_scaledSpace`, `isCBBSpace_scaledSpace`: the bounds `κ / c²`.
-/

@[expose] public section

open Set TauCeti TopComb.LengthSpaces
open scoped ENNReal NNReal

namespace TopComb.MetricConvergence

variable {X : Type*} [PseudoMetricSpace X] {c κ : ℝ}

theorem eVariationOn_toScaled_comp (c : ℝ) (γ : ℝ → X) (s : Set ℝ) :
    eVariationOn (toScaled c ∘ γ) s = ‖c‖ₑ * eVariationOn γ s := by
  simp only [eVariationOn, Function.comp_apply, edist_toScaled, ENNReal.mul_iSup, Finset.mul_sum]

theorem isCurveJoining_toScaled_comp {γ : ℝ → X} {x y : X} (h : IsCurveJoining γ x y) :
    IsCurveJoining (toScaled c ∘ γ) (toScaled c x) (toScaled c y) where
  continuousOn := (continuous_toScaled c).comp_continuousOn h.continuousOn
  source := by rw [Function.comp_apply, h.source]
  target := by rw [Function.comp_apply, h.target]

theorem _root_.TauCeti.IsGeodesicSegment.toScaled {γ : ℝ → X} {x y : X}
    (h : IsGeodesicSegment γ x y) :
    IsGeodesicSegment (toScaled c ∘ γ) (toScaled c x) (toScaled c y) where
  source := by rw [Function.comp_apply, h.source]
  target := by rw [Function.comp_apply, h.target]
  dist_eq s hs t ht := by
    rw [Function.comp_apply, Function.comp_apply, dist_toScaled, dist_toScaled,
      h.dist_eq s hs t ht]
    ring

/-- For `c ≠ 0` the spaces `X` and `cX` have the same geodesic segments. -/
theorem isGeodesicSegment_toScaled_comp_iff (hc : c ≠ 0) {γ : ℝ → X} {x y : X} :
    IsGeodesicSegment (toScaled c ∘ γ) (toScaled c x) (toScaled c y) ↔ IsGeodesicSegment γ x y := by
  refine ⟨fun h ↦ ⟨(toScaled c).injective h.source, (toScaled c).injective h.target,
    fun s hs t ht ↦ ?_⟩, fun h ↦ h.toScaled⟩
  have := h.dist_eq s hs t ht
  rw [Function.comp_apply, Function.comp_apply, dist_toScaled, dist_toScaled, mul_left_comm] at this
  exact mul_left_cancel₀ (abs_ne_zero.2 hc) this

/-- If `X` is a length space, then so is `cX`. -/
instance [NeZero c] [IsLengthSpace X] : IsLengthSpace (ScaledSpace c X) := by
  refine .of_exists_eVariationOn_lt fun x y r hr ↦ ?_
  obtain ⟨x, rfl⟩ := (toScaled c).surjective x
  obtain ⟨y, rfl⟩ := (toScaled c).surjective y
  have hc : ‖c‖ₑ ≠ 0 := by simpa using NeZero.ne c
  rw [edist_toScaled, mul_comm, ← ENNReal.lt_div_iff_mul_lt (.inl hc) (.inl eNorm_ne_top)] at hr
  obtain ⟨γ, hγ, hl⟩ := IsLengthSpace.exists_eVariationOn_lt hr
  refine ⟨_, isCurveJoining_toScaled_comp hγ, ?_⟩
  rwa [eVariationOn_toScaled_comp, mul_comm,
    ← ENNReal.lt_div_iff_mul_lt (.inl hc) (.inl eNorm_ne_top)]

/-- If `X` is a geodesic space, then so is `cX`. -/
instance [IsGeodesicSpace X] : IsGeodesicSpace (ScaledSpace c X) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment ((toScaled c).symm x)
    ((toScaled c).symm y)
  exact ⟨_, hγ.toScaled⟩

/-- If `X` has curvature at most `κ` in the large, then `cX` has curvature at most `κ / c²`. -/
theorem isCATSpace_scaledSpace (hc : c ≠ 0) [IsCATSpace κ X] :
    IsCATSpace (κ / c ^ 2) (ScaledSpace c X) := by
  rw [← sq_abs]
  exact IsCATSpace.of_dilation (κ := κ) (abs_pos.2 hc) (dist_toScaled c) (toScaled c).surjective

/-- If `X` has curvature at least `κ` in the large, then `cX` has curvature at least `κ / c²`. -/
theorem isCBBSpace_scaledSpace (hc : c ≠ 0) [IsCBBSpace κ X] :
    IsCBBSpace (κ / c ^ 2) (ScaledSpace c X) := by
  rw [← sq_abs]
  exact IsCBBSpace.of_dilation (κ := κ) (abs_pos.2 hc) (dist_toScaled c) (toScaled c).surjective

end TopComb.MetricConvergence
