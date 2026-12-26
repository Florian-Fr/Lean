module

public import TopComb.OddFunctionTubes.OddTube
public import TopComb.TransformationGroups.InvolutionOrder.OddFunction

/-!
# The normal bundle of the fixed set of an involution of a Euclidean space

The fibres of the normal bundle of the fixed set `F` of a smooth involution `J` are the images of
the projections `(1 - dJ_x) / 2`, `x ∈ F`, of `TopComb.OddFunctionTubes.normalPart`.

* `TopComb.OddFunctionTubes.finrank_normalPart_add`: `dim ν_x + dim F = dim E`;
* `TopComb.OddFunctionTubes.finrank_normalPart_eq`: the fibres have the same dimension;
* `TopComb.OddFunctionTubes.exists_norm_normalPart_le`: the projections are bounded if `J` is
  homogeneous of degree one outside of a ball.
-/

public section

noncomputable section

open Set Filter Topology Module

open scoped ContDiff

namespace TopComb.OddFunctionTubes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : E → E}

theorem normalPart_eq_zero_iff {x a : E} : normalPart J x a = 0 ↔ fderiv ℝ J x a = a := by
  rw [normalPart_apply, smul_eq_zero, sub_eq_zero, eq_comm (a := a)]
  exact or_iff_right (by norm_num)

variable [FiniteDimensional ℝ E]

/-- **The dimension of the fibres of the normal bundle.** -/
theorem finrank_normalPart_add (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J) {x : E}
    (hx : J x = x) : finrank ℝ (fixedVectors (normalPart J x)) + finrank ℝ (fixedSpace J x) =
      finrank ℝ E := by
  have h1 := (normalPart J x : E →ₗ[ℝ] E).finrank_range_add_finrank_ker
  have h2 : LinearMap.range (normalPart J x : E →ₗ[ℝ] E) = fixedVectors (normalPart J x) := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      exact normalPart_idem hJ hi hx b
    · exact fun ha => ⟨a, ha⟩
  have h3 : LinearMap.ker (normalPart J x : E →ₗ[ℝ] E) = fixedSpace J x := by
    ext a
    exact normalPart_eq_zero_iff
  rwa [h2, h3] at h1

/-- The fibres of the normal bundle over a connected fixed set have the same dimension. -/
theorem finrank_normalPart_eq (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J)
    (hF : IsPreconnected {x | J x = x}) {x y : E} (hx : J x = x) (hy : J y = y) :
    finrank ℝ (fixedVectors (normalPart J y)) = finrank ℝ (fixedVectors (normalPart J x)) := by
  have h1 := finrank_normalPart_add hJ hi hx
  have h2 := finrank_normalPart_add hJ hi hy
  have h3 := finrank_fixedSpace_eq hJ hi hF hx hy
  omega

/-- **Derivatives of homogeneous maps**: if `J(t z) = t J(z)` for `t ≥ 1` and `|z| > R`, then
the projections `(1 - dJ_x) / 2` are bounded. -/
theorem exists_norm_normalPart_le (hJ : ContDiff ℝ ∞ J) {R : ℝ}
    (hh : ∀ z, R < ‖z‖ → ∀ t : ℝ, 1 ≤ t → J (t • z) = t • J z) :
    ∃ C, ∀ x, ‖normalPart J x‖ ≤ C := by
  let r := max R 0 + 1
  have hr : 0 < r := by positivity
  have hR : R < r := (le_max_left R 0).trans_lt (lt_add_one _)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
    (contDiff_normalPart hJ).continuous.continuousOn
  refine ⟨C, fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ r
  · exact hC x (mem_closedBall_zero_iff.2 hx)
  have hx0 : 0 < ‖x‖ := hr.trans (not_le.1 hx)
  let t := ‖x‖ / r
  have ht : 1 ≤ t := (one_le_div hr).2 (not_le.1 hx).le
  have ht0 : t ≠ 0 := by positivity
  let z := t⁻¹ • x
  have hz : ‖z‖ = r := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_div,
      div_mul_cancel₀ _ hx0.ne']
  have hzx : t • z = x := smul_inv_smul₀ ht0 x
  have h1 : fderiv ℝ J x = fderiv ℝ J z := by
    have h2 : HasFDerivAt J (fderiv ℝ J x) (t • z) := by
      rw [hzx]
      exact (hJ.differentiable (by simp) x).hasFDerivAt
    have h3 := h2.comp z ((hasFDerivAt_id z).const_smul t)
    have h4 := (hJ.differentiable (by simp) z).hasFDerivAt.const_smul t
    have h5 := h3.unique (h4.congr_of_eventuallyEq (by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show R < ‖z‖ by rwa [hz])] with w hw using hh w hw t ht))
    refine ContinuousLinearMap.ext fun a => smul_right_injective E ht0 ?_
    have h6 := DFunLike.congr_fun h5 a
    change fderiv ℝ J x (t • a) = t • fderiv ℝ J z a at h6
    change t • fderiv ℝ J x a = t • fderiv ℝ J z a
    rw [← h6, map_smul]
  have h2 : normalPart J x = normalPart J z := by rw [normalPart, normalPart, h1]
  rw [h2]
  exact hC z (mem_closedBall_zero_iff.2 hz.le)

end TopComb.OddFunctionTubes
