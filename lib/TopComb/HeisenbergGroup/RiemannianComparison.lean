module

public import TopComb.HeisenbergGroup.ShortestPaths
public import TauCeti.Geometry.Manifold.Riemannian.Distance
import TopComb.CarnotCaratheodory.Curves
import TopComb.MetricCurves.FinslerLength
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The Riemannian and the Carnot–Carathéodory distance of the Heisenberg group

The left invariant Riemannian metric `dx² + dy² + (dz - x dy)²` of the Heisenberg group
(`TauCeti.Nil`) agrees with the metric of the Carnot–Carathéodory distance on the horizontal
directions. The two distances differ at most by a constant:

* `riemannianEDist_le_edist`: the Riemannian distance `d` is at most the Carnot–Carathéodory
  distance `d_H`, since every admissible path is a path;
* `dist_le_add_of_path`: a path of Riemannian length `ℓ` between two points has a projection of
  length at most `ℓ`, and the height of the end point differs at most by `ℓ` from the height of the
  end point of the lift of the projection. By `dist_one_le_add_div` it follows that
  `d_H ≤ d + 4π` (`dist_le_riemannianDist_add`).
* `tendsto_riemannianDist_div_dist`: the quotient of the distances tends to `1` as the distance
  tends to infinity.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 5.4.3.
-/

@[expose] public section

open Bundle Set MeasureTheory TauCeti Complex Filter
open TopComb.CarnotCaratheodory TopComb.LengthStructures
open scoped Real ENNReal NNReal ComplexConjugate Topology Manifold

namespace TopComb.HeisenbergGroup

/-- The norm of the vector `v` at the point `p` for the metric `dx² + dy² + (dz - x dy)²`. -/
noncomputable def riemannianNorm (p v : ℝ × ℝ × ℝ) : ℝ :=
  √(v.1 ^ 2 + v.2.1 ^ 2 + (v.2.2 - p.1 * v.2.1) ^ 2)

theorem norm_planar_le_riemannianNorm (p v : ℝ × ℝ × ℝ) :
    ‖(⟨v.1, v.2.1⟩ : ℂ)‖ ≤ riemannianNorm p v := by
  rw [riemannianNorm, norm_eq_sqrt_sq_add_sq]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem abs_sub_le_riemannianNorm (p v : ℝ × ℝ × ℝ) :
    |v.2.2 - p.1 * v.2.1| ≤ riemannianNorm p v := by
  rw [riemannianNorm, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))

/-- On horizontal vectors the Riemannian norm is the norm of the Carnot–Carathéodory distance. -/
theorem ofReal_riemannianNorm_le (p v : ℝ × ℝ × ℝ) :
    ENNReal.ofReal (riemannianNorm p v) ≤ controlNorm leftFields p v := by
  by_cases h : v.2.2 = p.1 * v.2.1
  · rw [controlNorm_leftFields_of_eq h, ← ofReal_norm, riemannianNorm, norm_eq_sqrt_sq_add_sq, h]
    simp
  · rw [controlNorm_leftFields_of_ne h]
    exact le_top

/-- The norm of a tangent vector of `Nil` in the coordinates. -/
theorem enorm_tangent (p : Nil) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) : ‖v‖ₑ =
    ENNReal.ofReal (riemannianNorm (Nil.toProd p) (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v)) := by
  rw [← ofReal_norm, norm_eq_sqrt_real_inner, Nil.inner_def, riemannianNorm]
  congr 2
  simp only [Nil.fst_toProd]
  ring

/-- The length of a path in the coordinates. -/
theorem pathELength_toProd_symm {c : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (hc : ∀ t ∈ Ioo a b, DifferentiableAt ℝ c t) :
    Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) (fun t => Nil.toProd.symm (c t)) a b =
      ∫⁻ t in Ioc a b, ENNReal.ofReal (riemannianNorm (c t) (deriv c t)) := by
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo, ← restrict_Ioo_eq_restrict_Ioc]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Nil.toProd.symm (c t) :=
    (Nil.contMDiff_toProd_symm (n := 1)).mdifferentiable one_ne_zero (c t)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) c t := (hc t ht).mdifferentiableAt
  have h3 := mfderiv_comp_apply t h1 h2 (1 : ℝ)
  have h4 : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (Nil.toProd.symm (c t))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (Nil.toProd.symm ∘ c) t 1) = deriv c t := by
    refine (congrArg (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (Nil.toProd.symm (c t))) h3).trans ?_
    refine (Nil.tangentSpaceCastModel_mfderiv_toProd_symm _ _).trans ?_
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv
  refine (enorm_tangent _ _).trans ?_
  exact congrArg _ (congrArg₂ riemannianNorm (Nil.toProd.apply_symm_apply _) h4)

namespace Heis

/-- **The Riemannian distance** of two points of the group, for the left invariant metric
`dx² + dy² + (dz - x dy)²`. -/
noncomputable def riemannianEDist (p q : Heis) : ℝ≥0∞ :=
  Manifold.riemannianEDist 𝓘(ℝ, ℝ × ℝ × ℝ) (ofNil.symm p) (ofNil.symm q)

/-- The Riemannian distance as a real number. -/
noncomputable def riemannianDist (p q : Heis) : ℝ := (riemannianEDist p q).toReal

theorem riemannianEDist_ne_top (p q : Heis) : riemannianEDist p q ≠ ∞ :=
  Manifold.riemannianEDist_ne_top _ _ _

theorem riemannianDist_nonneg (p q : Heis) : 0 ≤ riemannianDist p q := ENNReal.toReal_nonneg

private theorem riemannianEDist_le_of_isPiecewiseC1 {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (hγ : IsPiecewiseC1 γ a b) : Manifold.riemannianEDist 𝓘(ℝ, ℝ × ℝ × ℝ)
      (Nil.toProd.symm (γ a)) (Nil.toProd.symm (γ b)) ≤
        ∫⁻ t in Ioc a b, controlNorm leftFields (γ t) (deriv γ t) := by
  induction hγ with
  | @of a b hab h =>
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1
        (fun t => Nil.toProd.symm (γ t)) (Icc a b) :=
      Nil.contMDiff_toProd_symm.comp_contMDiffOn (contMDiffOn_iff_contDiffOn.2 h)
    refine (Manifold.riemannianEDist_le_pathELength h1 rfl rfl hab).trans ?_
    rw [pathELength_toProd_symm fun t ht =>
      (h.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht.1 ht.2)]
    exact lintegral_mono fun t => ofReal_riemannianNorm_le _ _
  | @trans a b c h1 h2 ih1 ih2 =>
    refine (Manifold.riemannianEDist_triangle).trans ((add_le_add ih1 ih2).trans_eq ?_)
    rw [← Ioc_union_Ioc_eq_Ioc h1.le h2.le,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

/-- **The Riemannian distance is at most the Carnot–Carathéodory distance.** -/
theorem riemannianEDist_le_edist (p q : Heis) : riemannianEDist p q ≤ edist p q := by
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨γ, a, b, hγ, h1, h2, h3⟩ := edist_lt_iff.1 hr
  refine lt_of_le_of_lt ?_ h3
  have h := riemannianEDist_le_of_isPiecewiseC1 hγ
  rw [h1, h2] at h
  have h4 (p : Heis) : Nil.toProd.symm (coords p) = ofNil.symm p :=
    Nil.toProd.symm_apply_apply (ofNil.symm p)
  rwa [h4, h4] at h

theorem riemannianDist_le_dist (p q : Heis) : riemannianDist p q ≤ dist p q := by
  rw [riemannianDist, dist_edist]
  exact ENNReal.toReal_mono (edist_ne_top p q) (riemannianEDist_le_edist p q)

/-- **A path of Riemannian length less than `r` bounds the Carnot–Carathéodory distance** by
`r + 4π`. -/
theorem dist_le_add_of_path {p q : Heis} {c : ℝ → ℝ × ℝ × ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hc : ContDiffOn ℝ 1 c (Icc a b)) (hp : c a = coords p) (hq : c b = coords q)
    (h : ∫⁻ t in Ioc a b, ENNReal.ofReal (riemannianNorm (c t) (deriv c t)) ≤ ENNReal.ofReal r)
    (hr : 0 ≤ r) : dist p q ≤ r + 4 * π := by
  have hcp : IsPiecewiseC1 c a b := .of hab hc
  have hcac := absolutelyContinuousOnInterval_of_isPiecewiseC1 hcp
  set η : ℝ → ℂ := fun t => planarCLM (c t) with hη
  have hηp : IsPiecewiseC1 η a b := hcp.clm_comp planarCLM
  have hηac : AbsolutelyContinuousOnInterval η a b :=
    absolutelyContinuousOnInterval_of_isPiecewiseC1 hηp
  have hηa : η a = planar p := by simp [hη, hp]
  have hηb : η b = planar q := by simp [hη, hq]
  have hdiff : ∀ᵐ t, t ∈ Ioc a b → HasDerivAt c (deriv c t) t := by
    filter_upwards [ae_differentiableAt_of_absolutelyContinuous hcac] with t ht htI
    exact (ht (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self htI)).hasDerivAt
  have hηd {t : ℝ} (ht : HasDerivAt c (deriv c t) t) :
      deriv η t = ⟨(deriv c t).1, (deriv c t).2.1⟩ :=
    (planarCLM.hasFDerivAt.comp_hasDerivAt t ht).deriv
  -- The projection is not longer.
  have hlen : eVariationOn η (Icc a b) ≤ ENNReal.ofReal r := by
    rw [hηp.eVariationOn_eq]
    refine le_trans (lintegral_mono_ae ?_) h
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [hdiff] with t ht htI
    rw [hηd (ht htI), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_planar_le_riemannianNorm _ _)
  -- The difference of the heights.
  set A := signedArea η a b with hA
  have harea : |height q - height p - A| ≤ r := by
    set f : ℝ → ℝ := fun t => (c t).2.2 - (c t).1 * (c t).2.1 / 2 with hf
    have hfac : AbsolutelyContinuousOnInterval f a b :=
      AbsolutelyContinuousOnInterval.comp_of_contDiffAt hcac
        (φ := fun u : ℝ × ℝ × ℝ => u.2.2 - u.1 * u.2.1 / 2) fun x _ => by fun_prop
    have h1 : height q - height p - A = ∫ t in a..b, (deriv f t -
        ((η t).re * (deriv η t).im - (η t).im * (deriv η t).re) / 2) := by
      rw [intervalIntegral.integral_sub hfac.intervalIntegrable_deriv_of_finiteDimensional
        ((intervalIntegrable_signedArea hηac).div_const 2),
        hfac.integral_deriv_eq_sub_of_finiteDimensional, intervalIntegral.integral_div, hA,
        signedArea_def, hf, height, height, ← hp, ← hq]
    rw [h1, intervalIntegral.integral_of_le hab, ← Real.norm_eq_abs, ← toReal_eNorm]
    refine ENNReal.toReal_le_of_le_ofReal hr ((eNorm_integral_le_lintegral_eNorm _).trans
      (le_trans (lintegral_mono_ae ?_) h))
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [hdiff] with t ht htI
    have h6 := ht htI
    have hx : HasDerivAt (fun t => (c t).1) (deriv c t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h6
    have hyz : HasDerivAt (fun t => (c t).2) (deriv c t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h6
    have hy : HasDerivAt (fun t => (c t).2.1) (deriv c t).2.1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hyz
    have hz : HasDerivAt (fun t => (c t).2.2) (deriv c t).2.2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hyz
    have h7 : deriv f t - ((η t).re * (deriv η t).im - (η t).im * (deriv η t).re) / 2 =
        (deriv c t).2.2 - (c t).1 * (deriv c t).2.1 := by
      have hfd : HasDerivAt f ((deriv c t).2.2 -
          ((deriv c t).1 * (c t).2.1 + (c t).1 * (deriv c t).2.1) / 2) t :=
        hz.sub ((hx.mul hy).div_const 2)
      rw [hfd.deriv, hηd h6]
      simp only [hη, planarCLM_apply]
      ring
    rw [h7, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_riemannianNorm _ _)
  -- The lift of the projection ends over the same point.
  set q' : Heis := mk (planar q) (height p + A) with hq'
  have h1 : dist p q' ≤ r := by
    have h2 := edist_lift_le (h := height p) (AbsolutelyContinuousOnInterval.refl η a) hηac hab
    rw [lift_self, hηa, mk_planar_height, lift, hηb] at h2
    rw [dist_edist]
    exact ENNReal.toReal_le_of_le_ofReal hr (h2.trans hlen)
  have h2 := dist_one_le_add_div (p := p⁻¹ * q') (q := p⁻¹ * q) (by simp [hq'])
  rw [← dist_eq_dist_one, ← dist_eq_dist_one] at h2
  have h3 : height (p⁻¹ * q') - height (p⁻¹ * q) = -(height q - height p - A) := by
    rw [height_inv_mul, height_inv_mul, hq', height_mk, planar_mk]
    ring
  rw [h3, abs_neg] at h2
  rcases le_or_gt (dist p q) r with h4 | h4
  · linarith [Real.pi_pos]
  · have h5 : 0 < dist p q := hr.trans_lt h4
    have h6 : 4 * π * |height q - height p - A| / dist p q ≤ 4 * π := by
      rw [div_le_iff₀ h5]
      gcongr
      exact harea.trans h4.le
    linarith

/-- **The two distances differ at most by a constant**: `d_H ≤ d + 4π`. -/
theorem dist_le_riemannianDist_add (p q : Heis) : dist p q ≤ riemannianDist p q + 4 * π := by
  refine le_of_forall_gt_imp_ge_of_dense fun r' hr' => ?_
  have h1 : riemannianDist p q < r' - 4 * π := by linarith
  have hr : 0 < r' - 4 * π := (riemannianDist_nonneg p q).trans_lt h1
  have h2 : riemannianEDist p q < ENNReal.ofReal (r' - 4 * π) := by
    rwa [ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDist_ne_top p q)]
  obtain ⟨γ, h3, h4, h5, h6⟩ := Manifold.exists_lt_of_riemannianEDist_lt h2
  have h7 : ContDiffOn ℝ 1 (fun t => Nil.toProd (γ t)) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (Nil.contMDiff_toProd.comp_contMDiffOn h5)
  have h8 := pathELength_toProd_symm (c := fun t => Nil.toProd (γ t)) (a := 0) (b := 1) fun t ht =>
    (h7.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  simp only [Equiv.symm_apply_apply] at h8
  have h9 := dist_le_add_of_path (p := p) (q := q) zero_le_one h7 (congrArg Nil.toProd h3)
    (congrArg Nil.toProd h4) (h8 ▸ h6.le) hr.le
  linarith

/-- The absolute value of the difference of the distances is at most `4π`. -/
theorem abs_riemannianDist_sub_dist_le (p q : Heis) : |riemannianDist p q - dist p q| ≤ 4 * π := by
  rw [abs_le]
  constructor <;>
    linarith [riemannianDist_le_dist p q, dist_le_riemannianDist_add p q, Real.pi_pos]

/-- The Riemannian distance tends to infinity with the Carnot–Carathéodory distance, and
conversely. -/
theorem comap_riemannianDist_atTop :
    comap (fun x : Heis × Heis => riemannianDist x.1 x.2) atTop =
      comap (fun x : Heis × Heis => dist x.1 x.2) atTop := by
  refine le_antisymm ?_ ?_
  · refine tendsto_iff_comap.1 (tendsto_atTop_mono (fun x => riemannianDist_le_dist x.1 x.2) ?_)
    exact tendsto_comap
  · refine tendsto_iff_comap.1 (tendsto_atTop_mono (fun x => ?_)
      (tendsto_atTop_add_const_right _ (-(4 * π)) tendsto_comap))
    linarith [dist_le_riemannianDist_add x.1 x.2]

/-- **The quotient of the Riemannian and the Carnot–Carathéodory distance tends to `1`** as the
distance tends to infinity (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Exercise 5.4.19). -/
theorem tendsto_riemannianDist_div_dist :
    Tendsto (fun x : Heis × Heis => riemannianDist x.1 x.2 / dist x.1 x.2)
      (comap (fun x : Heis × Heis => dist x.1 x.2) atTop) (𝓝 1) := by
  set l := comap (fun x : Heis × Heis => dist x.1 x.2) atTop
  have h0 : Tendsto (fun x : Heis × Heis => dist x.1 x.2) l atTop := tendsto_comap
  have h1 : Tendsto (fun x : Heis × Heis => 1 - 4 * π / dist x.1 x.2) l (𝓝 1) := by
    simpa using (h0.const_div_atTop (4 * π)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [h0.eventually_gt_atTop 0] with x hx
    rw [le_div_iff₀ hx, sub_mul, div_mul_cancel₀ _ hx.ne']
    linarith [dist_le_riemannianDist_add x.1 x.2]
  · filter_upwards [h0.eventually_gt_atTop 0] with x hx
    exact (div_le_one hx).2 (riemannianDist_le_dist x.1 x.2)

theorem tendsto_dist_div_riemannianDist :
    Tendsto (fun x : Heis × Heis => dist x.1 x.2 / riemannianDist x.1 x.2)
      (comap (fun x : Heis × Heis => riemannianDist x.1 x.2) atTop) (𝓝 1) := by
  rw [comap_riemannianDist_atTop]
  simpa using tendsto_riemannianDist_div_dist.inv₀ one_ne_zero

end Heis

end TopComb.HeisenbergGroup
