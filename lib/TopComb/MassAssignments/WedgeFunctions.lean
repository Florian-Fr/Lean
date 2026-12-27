module

public import TopComb.MassAssignments.UniformSphere
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Caps and spherical wedges

Let `V` be a Euclidean space. A pair `v = (t, w) ∈ ℝ ⊕ V` defines the affine function
`u ↦ t + ⟪u, w⟫`, and it cuts the unit sphere `S(V)` into the two caps `C(v) = {t + ⟪u, w⟫ ≥ 0}` and
`C(-v)`. If `U` is a subspace of `V` and `w ∈ U`, then the caps `C(v)` and `C(-v)` of `S(U)` give
the two *wedges* `W(v, U)` and `W(-v, U)` in `S(V)`: the wedge `W(v, U)` is the join of the cap
`C(v)` of `S(U)` and of the sphere `S(Uᗮ)`, that is, the set of the points `cos θ • u + sin θ • y`
with `u ∈ C(v)`, `y ∈ S(Uᗮ)`, `0 ≤ θ ≤ π / 2`.

* `TopComb.MassAssignments.wedgeFun U v`: the function `x ↦ t ‖P_U x‖ + ⟪x, w⟫` on `V`, where `P_U`
  is the orthogonal projection onto `U`. It is continuous, positively homogeneous and odd in `v`;
* `TopComb.MassAssignments.wedgeFun_cos_sin`: its value at `cos θ • u + sin θ • y` is
  `cos θ * (t + ⟪u, w⟫)`. Therefore `{x ∈ S(V) | 0 < wedgeFun U v x}` is the open wedge, the
  complement in `S(V)` of `W(-v, U) ∪ S(Uᗮ)`;
* `TopComb.MassAssignments.wedgeFun_pos_iff`: a point `x` that is not orthogonal to `U` lies in the
  open wedge if and only if its projection to `S(U)` lies in the open cap;
* `TopComb.MassAssignments.wedgeFun_nonneg_iff`: the closed wedge as the join of a cap and a sphere;
* `TopComb.MassAssignments.toSphere_setOf_wedgeFun_eq_zero`: if `dim U ≥ 2` and `v ≠ 0`, the
  zero set of `wedgeFun U v` in `S(V)`, the common boundary of the wedges, is a null set. For
  `dim U = 1` this does not hold: if `w` is a unit vector of the line `U` and `|t| = 1`, then the
  zero set is a closed half sphere.

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104, arXiv:2303.01085, Section 9.
* P. Schnider, *Equipartitions with wedges and cones*, arXiv:1910.13352.
* P. Soberón, Y. Takahashi, *Lifting methods in mass partition problems*, Int. Math. Res. Not. IMRN.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Module
open scoped RealInnerProductSpace

namespace TopComb.MassAssignments

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Submodule ℝ V} {v : WithLp 2 (ℝ × V)}

/-- The function `x ↦ t ‖P_U x‖ + ⟪x, w⟫` for a subspace `U` of `V` and a pair `v = (t, w)`. For
`w ∈ U` it is positive on the open wedge in `S(V)` over the cap `{u ∈ S(U) | t + ⟪u, w⟫ > 0}`. -/
def wedgeFun (U : Submodule ℝ V) (v : WithLp 2 (ℝ × V)) (x : V) : ℝ :=
  v.fst * ‖U.starProjection x‖ + ⟪x, v.snd⟫

theorem continuous_wedgeFun (U : Submodule ℝ V) (v : WithLp 2 (ℝ × V)) :
    Continuous (wedgeFun U v) :=
  (continuous_const.mul U.starProjection.continuous.norm).add (continuous_id.inner continuous_const)

@[simp] theorem wedgeFun_neg (U : Submodule ℝ V) (v : WithLp 2 (ℝ × V)) (x : V) :
    wedgeFun U (-v) x = -wedgeFun U v x := by
  simp only [wedgeFun, WithLp.neg_fst, WithLp.neg_snd, inner_neg_right]
  ring

/-- The function `wedgeFun U v` is positively homogeneous. -/
theorem wedgeFun_smul (U : Submodule ℝ V) (v : WithLp 2 (ℝ × V)) {c : ℝ} (hc : 0 ≤ c) (x : V) :
    wedgeFun U v (c • x) = c * wedgeFun U v x := by
  rw [wedgeFun, map_smul, norm_smul, real_inner_smul_left, Real.norm_of_nonneg hc, wedgeFun]
  ring

/-- **Caps.** For `U = V` the function is the affine function `t + ⟪x, w⟫` on the unit sphere. -/
theorem wedgeFun_of_mem {x : V} (hx : x ∈ U) (h1 : ‖x‖ = 1) (v : WithLp 2 (ℝ × V)) :
    wedgeFun U v x = v.fst + ⟪x, v.snd⟫ := by
  rw [wedgeFun, U.starProjection_eq_self_iff.2 hx, h1, mul_one]

/-- **Wedges as joins.** At the point `cos θ • u + sin θ • y` of the join of `S(U)` and `S(Uᗮ)` the
function `wedgeFun U (t, w)`, `w ∈ U`, has the value `cos θ * (t + ⟪u, w⟫)`. -/
theorem wedgeFun_cos_sin (hv : v.snd ∈ U) {u y : V} (hu : u ∈ U) (hu1 : ‖u‖ = 1) (hy : y ∈ Uᗮ)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    wedgeFun U v (Real.cos θ • u + Real.sin θ • y) = Real.cos θ * (v.fst + ⟪u, v.snd⟫) := by
  have h1 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  rw [wedgeFun, map_add, map_smul, map_smul, U.starProjection_eq_self_iff.2 hu,
    (U.starProjection_apply_eq_zero_iff).2 hy, smul_zero, add_zero, norm_smul, hu1,
    Real.norm_of_nonneg h1, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    Submodule.inner_left_of_mem_orthogonal hv hy]
  ring

/-- A point `x` that is not orthogonal to `U` lies in the open wedge over a cap of `S(U)` if and
only if the point `P_U x / ‖P_U x‖` lies in the open cap. -/
theorem wedgeFun_pos_iff (hv : v.snd ∈ U) {x : V} (hx : U.starProjection x ≠ 0) :
    0 < wedgeFun U v x ↔
      0 < v.fst + ⟪‖U.starProjection x‖⁻¹ • U.starProjection x, v.snd⟫ := by
  have h0 : 0 < ‖U.starProjection x‖ := norm_pos_iff.2 hx
  have h1 : ⟪U.starProjection x, v.snd⟫ = ⟪x, v.snd⟫ := by
    rw [U.inner_starProjection_left_eq_right, U.starProjection_eq_self_iff.2 hv]
  have h2 : wedgeFun U v x =
      ‖U.starProjection x‖ * (v.fst + ‖U.starProjection x‖⁻¹ * ⟪x, v.snd⟫) := by
    rw [mul_add, mul_inv_cancel_left₀ h0.ne', wedgeFun, mul_comm]
  rw [real_inner_smul_left, h1, h2, mul_pos_iff_of_pos_left h0]

theorem wedgeFun_eq_zero_of_mem_orthogonal (hv : v.snd ∈ U) {x : V} (hx : x ∈ Uᗮ) :
    wedgeFun U v x = 0 := by
  rw [wedgeFun, (U.starProjection_apply_eq_zero_iff).2 hx,
    Submodule.inner_left_of_mem_orthogonal hv hx, norm_zero, mul_zero, add_zero]

/-- **The closed wedge is the join of a closed cap and a sphere.** Let `U ≠ V`, `w ∈ U`, and assume
that the closed cap `{u ∈ S(U) | t + ⟪u, w⟫ ≥ 0}` is not empty. A unit vector `x` satisfies
`t ‖P_U x‖ + ⟪x, w⟫ ≥ 0` if and only if it is `cos θ • u + sin θ • y` for some `0 ≤ θ ≤ π / 2`, some
`u` in the closed cap and some `y ∈ S(Uᗮ)`. -/
theorem wedgeFun_nonneg_iff (hv : v.snd ∈ U) (hU : U ≠ ⊤)
    (hcap : ∃ u ∈ U, ‖u‖ = 1 ∧ 0 ≤ v.fst + ⟪u, v.snd⟫) {x : V} (hx : ‖x‖ = 1) :
    0 ≤ wedgeFun U v x ↔ ∃ θ ∈ Icc 0 (Real.pi / 2), ∃ u ∈ U, ‖u‖ = 1 ∧ 0 ≤ v.fst + ⟪u, v.snd⟫ ∧
      ∃ y ∈ Uᗮ, ‖y‖ = 1 ∧ x = Real.cos θ • u + Real.sin θ • y := by
  constructor
  · intro h
    set p := U.starProjection x with hp
    have hpU : p ∈ U := U.starProjection_apply_mem x
    have hq : x - p ∈ Uᗮ := U.sub_starProjection_mem_orthogonal x
    have hpq : ‖p‖ ^ 2 + ‖x - p‖ ^ 2 = 1 := by
      have h1 := norm_add_sq_real p (x - p)
      rw [add_sub_cancel, hx, Submodule.inner_right_of_mem_orthogonal hpU hq] at h1
      linarith
    have hp1 : ‖p‖ ≤ 1 := by nlinarith [sq_nonneg ‖x - p‖, norm_nonneg p]
    have hcos : Real.cos (Real.arccos ‖p‖) = ‖p‖ :=
      Real.cos_arccos (by linarith [norm_nonneg p]) hp1
    have hsin : Real.sin (Real.arccos ‖p‖) = ‖x - p‖ := by
      rw [Real.sin_arccos, ← hpq, add_sub_cancel_left, Real.sqrt_sq (norm_nonneg _)]
    have hunit {z : V} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
    have hsmul {z : V} (hz : z ≠ 0) : ‖z‖ • ‖z‖⁻¹ • z = z :=
      smul_inv_smul₀ (norm_ne_zero_iff.2 hz) z
    obtain ⟨u, hu, hu1, hu2, hu3⟩ :
        ∃ u ∈ U, ‖u‖ = 1 ∧ 0 ≤ v.fst + ⟪u, v.snd⟫ ∧ ‖p‖ • u = p := by
      by_cases h0 : p = 0
      · obtain ⟨u, hu, hu1, hu2⟩ := hcap
        exact ⟨u, hu, hu1, hu2, by rw [h0, norm_zero, zero_smul]⟩
      · refine ⟨‖p‖⁻¹ • p, U.smul_mem _ hpU, hunit h0, ?_, hsmul h0⟩
        by_contra h1
        have h2 := (wedgeFun_pos_iff (U := U) (v := -v) (x := x) (by simpa using hv) h0).2 (by
          rw [WithLp.neg_fst, WithLp.neg_snd, inner_neg_right]
          linarith)
        rw [wedgeFun_neg] at h2
        linarith
    obtain ⟨y, hy, hy1, hy2⟩ : ∃ y ∈ Uᗮ, ‖y‖ = 1 ∧ ‖x - p‖ • y = x - p := by
      by_cases h0 : x - p = 0
      · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (fun h1 => hU (Submodule.orthogonal_eq_bot_iff.1 h1) : Uᗮ ≠ ⊥)
        exact ⟨‖y‖⁻¹ • y, Uᗮ.smul_mem _ hy, hunit hy0, by rw [h0, norm_zero, zero_smul]⟩
      · exact ⟨‖x - p‖⁻¹ • (x - p), Uᗮ.smul_mem _ hq, hunit h0, hsmul h0⟩
    refine ⟨Real.arccos ‖p‖, ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 (norm_nonneg _)⟩, u,
      hu, hu1, hu2, y, hy, hy1, ?_⟩
    rw [hcos, hsin, hu3, hy2, add_sub_cancel]
  · rintro ⟨θ, hθ, u, hu, hu1, hu2, y, hy, -, rfl⟩
    rw [wedgeFun_cos_sin hv hu hu1 hy hθ]
    exact mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩) hu2

/-! ### Null sets -/

/-- The zero set of a quadratic form that is not zero is a null set. -/
theorem volume_setOf_inner_eq_zero_of_quadratic [MeasurableSpace V] [BorelSpace V]
    (T : V →L[ℝ] V) {y : V} (hy : ⟪y, T y⟫ ≠ 0) : volume {x : V | ⟪x, T x⟫ = 0} = 0 := by
  let b := stdOrthonormalBasis ℝ V
  let p : MvPolynomial (Fin (finrank ℝ V)) ℝ :=
    ∑ i, ∑ l, MvPolynomial.C ⟪b i, T (b l)⟫ * (MvPolynomial.X i * MvPolynomial.X l)
  have hp (x : V) : MvPolynomial.eval (fun i => b.repr x i) p = ⟪x, T x⟫ := by
    conv_rhs => rw [← b.sum_repr x]
    simp only [p, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul, sum_inner,
      inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hp0 : p ≠ 0 := fun h => hy (by rw [← hp y, h, map_zero])
  have h1 : MeasurePreserving (fun x : V => fun i => b.repr x i) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).comp b.measurePreserving_repr
  have h2 := h1.quasiMeasurePreserving.preimage_null
    (MvPolynomial.volume_setOfPred_eval_eq_zero p hp0)
  refine measure_mono_null (fun x hx => ?_) h2
  exact (hp x).trans hx

/-- If `dim U ≥ 2` and `v = (t, w) ≠ 0`, then the zero set of `t ‖P_U x‖ + ⟪x, w⟫` is a
null set in `V`. -/
theorem volume_setOf_wedgeFun_eq_zero [MeasurableSpace V] [BorelSpace V] (hU : 2 ≤ finrank ℝ U)
    (h0 : v ≠ 0) : volume {x : V | wedgeFun U v x = 0} = 0 := by
  -- The quadratic form `t² ‖P_U x‖² - ⟪x, w⟫²`.
  let T : V →L[ℝ] V := (v.fst ^ 2) • U.starProjection -
    (innerSL ℝ v.snd).smulRight v.snd
  have hT (x : V) : ⟪x, T x⟫ = v.fst ^ 2 * ‖U.starProjection x‖ ^ 2 - ⟪x, v.snd⟫ ^ 2 := by
    have h1 : ⟪x, U.starProjection x⟫ = ‖U.starProjection x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, U.inner_starProjection_left_eq_right,
        U.starProjection_eq_self_iff.2 (U.starProjection_apply_mem x)]
    simp only [T, _root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_right,
      real_inner_smul_right, h1, real_inner_comm x v.snd]
    ring
  have h1 : ∃ y, ⟪y, T y⟫ ≠ 0 := by
    by_cases ht : v.fst = 0
    · have hw : v.snd ≠ 0 := fun h => h0 (WithLp.ofLp_injective 2 (Prod.ext ht h))
      refine ⟨v.snd, ?_⟩
      rw [hT, ht, real_inner_self_eq_norm_sq]
      have := norm_pos_iff.2 hw
      simp [hw]
    · -- A vector of `U` that is orthogonal to `w`.
      obtain ⟨y, hy, hy0⟩ : ∃ y : U, ⟪(y : V), v.snd⟫ = 0 ∧ y ≠ 0 := by
        have h2 : 0 < finrank ℝ (LinearMap.ker ((innerSL ℝ v.snd).toLinearMap.comp U.subtype)) := by
          have h3 := LinearMap.finrank_range_add_finrank_ker
            ((innerSL ℝ v.snd).toLinearMap.comp U.subtype)
          have h4 := Submodule.finrank_le (LinearMap.range
            ((innerSL ℝ v.snd).toLinearMap.comp U.subtype))
          rw [finrank_self] at h4
          omega
        have := finrank_pos_iff.1 h2
        obtain ⟨y, hy⟩ := exists_ne (0 : LinearMap.ker
          ((innerSL ℝ v.snd).toLinearMap.comp U.subtype))
        refine ⟨y, ?_, fun h => hy (Subtype.ext h)⟩
        rw [real_inner_comm]
        exact y.2
      refine ⟨y, ?_⟩
      rw [hT, hy, U.starProjection_eq_self_iff.2 y.2]
      have : ‖(y : V)‖ ≠ 0 := norm_ne_zero_iff.2 fun h => hy0 (Subtype.ext h)
      rw [zero_pow two_ne_zero, sub_zero]
      positivity
  obtain ⟨y, hy⟩ := h1
  refine measure_mono_null (fun x hx => ?_) (volume_setOf_inner_eq_zero_of_quadratic T hy)
  have h2 : v.fst * ‖U.starProjection x‖ = -⟪x, v.snd⟫ := eq_neg_of_add_eq_zero_left hx
  rw [mem_ofPred_eq, hT, ← mul_pow, h2]
  ring

/-- **The boundary of a wedge is a null set** of the surface measure of the unit sphere if
`dim U ≥ 2`. -/
theorem toSphere_setOf_wedgeFun_eq_zero [MeasurableSpace V] [BorelSpace V] (hU : 2 ≤ finrank ℝ U)
    (h0 : v ≠ 0) :
    (volume : Measure V).toSphere {z | wedgeFun U v (z : V) = 0} = 0 := by
  have hm : MeasurableSet {z : sphere (0 : V) 1 | wedgeFun U v (z : V) = 0} :=
    (isClosed_eq ((continuous_wedgeFun U v).comp continuous_subtype_val)
      continuous_const).measurableSet
  rw [Measure.toSphere_apply' _ hm]
  refine mul_eq_zero_of_right _ (measure_mono_null ?_ (volume_setOf_wedgeFun_eq_zero hU h0))
  rintro _ ⟨t, ht, _, ⟨z, hz, rfl⟩, rfl⟩
  change wedgeFun U v (t • (z : V)) = 0
  rw [wedgeFun_smul U v ht.1.le, show wedgeFun U v (z : V) = 0 from hz, mul_zero]

end TopComb.MassAssignments
