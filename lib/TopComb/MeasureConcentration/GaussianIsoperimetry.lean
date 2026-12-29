module

public import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox
public import TauCeti.Topology.MetricSpace.Thickening
public import TopComb.MeasureConcentration.HeatFlowProfile
public import TopComb.MeasureConcentration.Neighbourhoods

/-!
# The isoperimetric inequality for the Gaussian measure

Let `γ` be the standard Gaussian measure of a Euclidean space and let `Φ` be the distribution
function of the standard Gaussian measure on the line. Among all sets of a given measure the
half-spaces have the closed `t`-neighbourhoods of the smallest measure: if `γ A ≥ Φ a`, then
`γ A_t ≥ Φ (a + t)` for all `t ≥ 0`.

The proof passes from functions to sets. For a function `g` with the Lipschitz constant `K` the
inequality `I (∫ Φ(g + s) dγ) ≤ √(1 + K²) ∫ φ(g + s) dγ` for the profile `I = φ ∘ Φ⁻¹` says that
the derivative of `Φ⁻¹ (∫ Φ(g + s) dγ)` with respect to `s` is at least `1 / √(1 + K²)`. This is
applied to the functions `K (s - d(x, A))`, and `K` tends to infinity.

* `TopComb.cdf_add_div_le_integral`: the inequality for bounded Lipschitz functions.
* `TopComb.cdf_add_le_measureReal_cthickening`: `γ A ≥ Φ a` implies `γ A_t ≥ Φ (a + t)`, for
  arbitrary sets `A`.
* `TopComb.stdGaussian_setOf_inner_le`: the measure of a half-space.
* `TopComb.measureReal_cthickening_halfSpace_le`: the comparison with half-spaces.
* `TopComb.measureReal_compl_cthickening_le_exp`: `γ A ≥ 1 / 2` implies
  `1 - γ A_t ≤ exp (-t² / 2) / 2`.
* `TopComb.hasConcentration_stdGaussian_exp`: concentration with the bound `exp (-t² / 2)`.

## References

* C. Borell, *The Brunn–Minkowski inequality in Gauss space*, Invent. Math. 30 (1975), 207–216.
* V. N. Sudakov, B. S. Tsirel'son, *Extremal properties of half-spaces for spherically invariant
  measures*, Zap. Nauchn. Sem. LOMI 41 (1974), 14–24.
* S. G. Bobkov, *An isoperimetric inequality on the discrete cube, and an elementary proof of the
  isoperimetric inequality in Gauss space*, Ann. Probab. 25 (1997), 206–214.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.2.
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability

open scoped NNReal RealInnerProductSpace Topology

namespace TopComb

private theorem continuous_cdf : Continuous (cdf (gaussianReal 0 1)) :=
  (contDiff_cdf_gaussianReal (n := 0) 0 one_ne_zero).continuous

private theorem strictMono_cdf : StrictMono (cdf (gaussianReal 0 1)) :=
  strictMono_cdf_gaussianReal 0 one_ne_zero

section Functions

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem integrable_cdf {g : Ω → ℝ} (hg : Measurable g) :
    Integrable (fun x => cdf (gaussianReal 0 1) (g x)) P := by
  refine Integrable.of_bound (continuous_cdf.measurable.comp hg).aestronglyMeasurable 1
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
  exact cdf_le_one _ _

private theorem integral_cdf_mono {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, f x ≤ g x) : ∫ x, cdf (gaussianReal 0 1) (f x) ∂P ≤
      ∫ x, cdf (gaussianReal 0 1) (g x) ∂P :=
  integral_mono (integrable_cdf hf) (integrable_cdf hg) fun x => strictMono_cdf.monotone (h x)

/-- The derivative of `∫ Φ(g + s) dP` with respect to `s`. -/
private theorem hasDerivAt_integral_cdf_add {g : Ω → ℝ} (hg : Measurable g) (s : ℝ) :
    HasDerivAt (fun s => ∫ x, cdf (gaussianReal 0 1) (g x + s) ∂P)
      (∫ x, gaussianPDFReal 0 1 (g x + s) ∂P) s := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => 1)
    (F' := fun s x => gaussianPDFReal 0 1 (g x + s)) univ_mem
    (.of_forall fun s => (integrable_cdf (hg.add_const s)).aestronglyMeasurable)
    (integrable_cdf (hg.add_const s))
    ((measurable_gaussianPDFReal 0 1).comp (hg.add_const s)).aestronglyMeasurable
    (.of_forall fun x s _ => ?_) (integrable_const 1) (.of_forall fun x s _ => ?_)).2
  · rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact gaussianPDFReal_zero_one_le_one _
  · exact ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (g x + s)).comp s
      ((hasDerivAt_id s).const_add (g x))).congr_deriv (mul_one _)

/-- The mean of `Φ(g)` lies strictly between `0` and `1` if `g` is bounded. -/
private theorem integral_cdf_mem_Ioo {g : Ω → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) : ∫ x, cdf (gaussianReal 0 1) (g x) ∂P ∈ Ioo (0 : ℝ) 1 := by
  have h1 := integral_cdf_mono (P := P) measurable_const hg fun x => (abs_le.1 (hM x)).1
  have h2 := integral_cdf_mono (P := P) hg measurable_const fun x => (abs_le.1 (hM x)).2
  rw [integral_const, probReal_univ, one_smul] at h1 h2
  exact ⟨(cdf_gaussianReal_pos 0 one_ne_zero _).trans_le h1,
    h2.trans_lt (cdf_gaussianReal_lt_one 0 one_ne_zero _)⟩

end Functions

/-- The inequality for functions that are continuously differentiable. -/
private theorem cdf_add_div_le_integral_of_contDiff {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) {K : ℝ≥0}
    (hK : LipschitzWith K g) {a c : ℝ} (hc : 0 ≤ c)
    (ha : cdf (gaussianReal 0 1) a ≤
      ∫ x, cdf (gaussianReal 0 1) (g x) ∂stdGaussian (EuclideanSpace ℝ ι)) :
    cdf (gaussianReal 0 1) (a + c / √(1 + K ^ 2)) ≤
      ∫ x, cdf (gaussianReal 0 1) (g x + c) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  set F : ℝ → ℝ := fun s => ∫ x, cdf (gaussianReal 0 1) (g x + s) ∂stdGaussian
    (EuclideanSpace ℝ ι) with hF
  have hgm := hg.continuous.measurable
  have hF01 : ∀ s, F s ∈ Ioo (0 : ℝ) 1 := fun s =>
    integral_cdf_mem_Ioo (hgm.add_const s) (M := M + |s|) fun x =>
      (abs_add_le _ _).trans (add_le_add_left (hM x) _)
  have hr : 0 < √(1 + (K : ℝ) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hd : ∀ s, HasDerivAt (fun s => (gaussianReal 0 1).quantile (F s) - s / √(1 + K ^ 2))
      ((gaussianProfile (F s))⁻¹ * (∫ x, gaussianPDFReal 0 1 (g x + s) ∂stdGaussian
        (EuclideanSpace ℝ ι)) - 1 / √(1 + K ^ 2)) s := fun s =>
    ((hasDerivAt_quantile_gaussianReal (hF01 s)).comp s (hasDerivAt_integral_cdf_add hgm s)).sub
      ((hasDerivAt_id s).div_const _)
  have hmono := monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt) fun s => by
    rw [(hd s).deriv, sub_nonneg, le_inv_mul_iff₀ (gaussianProfile_pos _), mul_one_div,
      div_le_iff₀' hr]
    refine gaussianProfile_integral_cdf_le (g := fun x => g x + s) (hg.add contDiff_const)
      (M := M + |s|) (fun x => (abs_add_le _ _).trans (add_le_add_left (hM x) _)) fun x => ?_
    rw [fderiv_add_const]
    exact norm_fderiv_le_of_lipschitz ℝ hK
  have h1 := hmono hc
  simp only [zero_div, sub_zero] at h1
  have h2 : a ≤ (gaussianReal 0 1).quantile (F 0) := by
    rw [← strictMono_cdf.le_iff_le, cdf_quantile_gaussianReal (hF01 0)]
    simpa [hF] using ha
  change _ ≤ F c
  rw [← cdf_quantile_gaussianReal (hF01 c)]
  exact strictMono_cdf.monotone (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lipschitz functions and the Gaussian measure.** Let `g` be a bounded function with the
Lipschitz constant `K`. If `∫ Φ(g) dγ ≥ Φ a`, then `∫ Φ(g + c) dγ ≥ Φ (a + c / √(1 + K²))` for all
`c ≥ 0`. The number `1 / √(1 + K²)` is the best possible one, because
`∫ Φ(g + c) dγ = Φ (c / √(1 + K²))` for the linear functions `g` of norm `K`. -/
theorem cdf_add_div_le_integral {g : E → ℝ} {M : ℝ} (hM : ∀ x, |g x| ≤ M) {K : ℝ≥0}
    (hK : LipschitzWith K g) {a c : ℝ} (hc : 0 ≤ c)
    (ha : cdf (gaussianReal 0 1) a ≤ ∫ x, cdf (gaussianReal 0 1) (g x) ∂stdGaussian E) :
    cdf (gaussianReal 0 1) (a + c / √(1 + K ^ 2)) ≤
      ∫ x, cdf (gaussianReal 0 1) (g x + c) ∂stdGaussian E := by
  -- transfer to coordinates
  set e := (stdOrthonormalBasis ℝ E).repr.symm with he
  have htr : ∀ s : ℝ, ∫ x, cdf (gaussianReal 0 1) (g x + s) ∂stdGaussian E =
      ∫ y, cdf (gaussianReal 0 1) (g (e y) + s) ∂stdGaussian
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := fun s => by
    rw [← stdGaussian_map e, integral_map e.continuous.measurable.aemeasurable
      (integrable_cdf (hK.continuous.measurable.add_const s)).aestronglyMeasurable]
  have h0 := htr 0
  simp only [add_zero] at h0
  rw [h0] at ha
  rw [htr]
  have hgK : LipschitzWith K (g ∘ e) := by simpa using hK.comp e.lipschitzWith
  have hgm : Measurable (g ∘ e) := hgK.continuous.measurable
  rcases hc.eq_or_lt with rfl | hc
  · simpa using ha
  -- the inequality with smaller numbers instead of `c`
  have key : ∀ s ∈ Ioo 0 c, cdf (gaussianReal 0 1) (a + s / √(1 + K ^ 2)) ≤
      ∫ y, cdf (gaussianReal 0 1) (g (e y) + c) ∂stdGaussian
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := fun s hs => by
    obtain ⟨h, hh, hhK, hdist⟩ := hgK.exists_contDiff_lipschitzWith_dist_lt
      (half_pos (sub_pos.2 hs.2))
    have h1 : ∀ y, |h y - g (e y)| ≤ (c - s) / 2 := fun y => by
      rw [← Real.dist_eq]
      exact (hdist y).le
    have hhm := hhK.continuous.measurable
    have h2 := cdf_add_div_le_integral_of_contDiff (g := fun y => h y + (c - s) / 2)
      ((hh.of_le (by exact_mod_cast le_top)).add contDiff_const) (M := M + (c - s))
      (fun y => by
        have h3 := abs_le.1 (h1 y)
        have h4 := abs_le.1 (hM (e y))
        rw [abs_le]
        constructor <;> linarith [hs.2]) (K := K)
      (by simpa using hhK.add (LipschitzWith.const ((c - s) / 2))) hs.1.le
      (ha.trans (integral_cdf_mono hgm (hhm.add_const _) fun y => by
        linarith [(abs_le.1 (h1 y)).1]))
    refine h2.trans (integral_cdf_mono ((hhm.add_const _).add_const _) (hgm.add_const c)
      fun y => ?_)
    linarith [(abs_le.1 (h1 y)).2]
  have hcont : Continuous fun s : ℝ => cdf (gaussianReal 0 1) (a + s / √(1 + K ^ 2)) :=
    continuous_cdf.comp (by fun_prop)
  refine le_of_tendsto (hcont.continuousWithinAt (s := Iio c) (x := c)) ?_
  filter_upwards [Ioo_mem_nhdsLT hc] with s hs
  exact key s hs

/-- **The isoperimetric inequality for the Gaussian measure.** Let `A` be any subset of a Euclidean
space. If `γ A ≥ Φ a`, then the closed `t`-neighbourhood of `A` has measure at least `Φ (a + t)`,
for all `t ≥ 0`. The number `Φ c` is the measure of the half-space `⟪v, x⟫ ≤ c`, where `v` is a
unit vector. -/
theorem cdf_add_le_measureReal_cthickening {A : Set E} {a : ℝ}
    (hA : cdf (gaussianReal 0 1) a ≤ (stdGaussian E).real A) {t : ℝ} (ht : 0 ≤ t) :
    cdf (gaussianReal 0 1) (a + t) ≤ (stdGaussian E).real (cthickening t A) := by
  refine le_measureReal_cthickening_of_isClosed (fun B hB hBa => ?_) hA
  have hpos := cdf_gaussianReal_pos 0 one_ne_zero (v := 1) a
  have hne : B.Nonempty := by
    by_contra! h
    rw [h, measureReal_empty] at hBa
    linarith
  refine le_measureReal_cthickening_of_forall_lt fun r hr => ?_
  set s := (r - t) / 2 with hs
  have hs0 : 0 < s := half_pos (sub_pos.2 hr)
  have hr0 : 0 ≤ r := ht.trans hr.le
  -- the inequality for smaller numbers instead of `a`
  have key : ∀ b < a, cdf (gaussianReal 0 1) (b + t) ≤
      (stdGaussian E).real (cthickening r B) := fun b hb => by
    have hNs : Tendsto (fun N : ℕ => (N : ℝ) * s) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hs0
    have hlarge : ∀ᶠ N : ℕ in atTop, cdf (gaussianReal 0 1) (b + N * t / √(1 + N ^ 2)) ≤
        (stdGaussian E).real (cthickening r B) + cdf (gaussianReal 0 1) (-(N * s)) := by
      have h1 : Tendsto (fun N : ℕ => cdf (gaussianReal 0 1) (N * s) *
          cdf (gaussianReal 0 1) a) atTop (𝓝 (1 * cdf (gaussianReal 0 1) a)) :=
        ((tendsto_cdf_atTop _).comp hNs).mul_const _
      rw [one_mul] at h1
      filter_upwards [h1.eventually_const_le (strictMono_cdf hb)] with N hN
      set g : E → ℝ := fun x => N * (s - min (infDist x B) r) with hg
      have hgK : LipschitzWith N g := by
        have h2 : LipschitzWith 1 fun x => s - min (infDist x B) r := by
          refine LipschitzWith.of_dist_le_mul fun x y => ?_
          have h3 := ((lipschitz_infDist_pt B).min_const r).dist_le_mul x y
          rw [Real.dist_eq] at h3 ⊢
          rwa [sub_sub_sub_cancel_left, abs_sub_comm]
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        have h3 := h2.dist_le_mul x y
        rw [Real.dist_eq] at h3 ⊢
        rw [hg, ← mul_sub, abs_mul, Nat.abs_cast]
        simpa using mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg N)
      have hgm := hgK.continuous.measurable
      have hgM : ∀ x, |g x| ≤ N * (s + r) := fun x => by
        rw [hg, abs_mul, Nat.abs_cast]
        refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (Nat.cast_nonneg N)
        · linarith [min_le_right (infDist x B) r]
        · linarith [le_min (infDist_nonneg (x := x) (s := B)) hr0]
      have h4 : cdf (gaussianReal 0 1) b ≤
          ∫ x, cdf (gaussianReal 0 1) (g x) ∂stdGaussian E := by
        refine hN.trans ((mul_le_mul_of_nonneg_left hBa (cdf_nonneg _ _)).trans ?_)
        rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
        refine (setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
          (integrable_cdf hgm).integrableOn hB.measurableSet fun x hx => ?_).trans
          (setIntegral_le_integral (integrable_cdf hgm) (.of_forall fun x => cdf_nonneg _ _))
        have h5 : g x = N * s := by
          simp only [hg, infDist_zero_of_mem hx, min_eq_left hr0, sub_zero]
        rw [h5]
      have h5 := cdf_add_div_le_integral hgM hgK (mul_nonneg (Nat.cast_nonneg N) ht) h4
      rw [NNReal.coe_natCast] at h5
      refine h5.trans ?_
      have h6 : ∀ x, cdf (gaussianReal 0 1) (g x + N * t) ≤
          (cthickening r B).indicator 1 x + cdf (gaussianReal 0 1) (-(N * s)) := fun x => by
        by_cases hx : x ∈ cthickening r B
        · rw [indicator_of_mem hx, Pi.one_apply]
          linarith [cdf_le_one (gaussianReal 0 1) (g x + N * t),
            cdf_nonneg (gaussianReal 0 1) (-(N * s))]
        · rw [indicator_of_notMem hx, zero_add]
          have h7 : r < infDist x B := not_le.1 fun h =>
            hx ((TauCeti.mem_cthickening_iff_infDist_le hne hr0).2 h)
          refine (congrArg _ ?_).le
          simp only [hg, min_eq_right h7.le, hs]
          ring
      have h8 : Integrable ((cthickening r B).indicator (1 : E → ℝ)) (stdGaussian E) :=
        (integrable_const (1 : ℝ)).indicator isClosed_cthickening.measurableSet
      refine (integral_mono (integrable_cdf (hgm.add_const _)) (h8.add (integrable_const _))
        h6).trans_eq ?_
      simp only [Pi.add_apply]
      rw [integral_add h8 (integrable_const _), integral_const, probReal_univ, one_smul,
        integral_indicator_one isClosed_cthickening.measurableSet]
    have h9 : Tendsto (fun N : ℕ => (stdGaussian E).real (cthickening r B) +
        cdf (gaussianReal 0 1) (-(N * s))) atTop
        (𝓝 ((stdGaussian E).real (cthickening r B) + 0)) :=
      ((tendsto_cdf_atBot _).comp (tendsto_neg_atTop_atBot.comp hNs)).const_add _
    have h10 : Tendsto (fun N : ℕ => cdf (gaussianReal 0 1) (b + N * t / √(1 + N ^ 2))) atTop
        (𝓝 (cdf (gaussianReal 0 1) (b + t))) := by
      have h11 : Continuous fun y : ℝ => cdf (gaussianReal 0 1) (b + t / √(y ^ 2 + 1)) :=
        continuous_cdf.comp (continuous_const.add (continuous_const.div (by fun_prop)
          fun y => (Real.sqrt_pos.2 (by positivity)).ne'))
      have h12 := (h11.tendsto 0).comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.sqrt_one,
        div_one] at h12
      refine h12.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have h13 : (1 : ℝ) + N ^ 2 = N ^ 2 * ((N : ℝ)⁻¹ ^ 2 + 1) := by field_simp
      simp only [Function.comp_apply]
      rw [h13, Real.sqrt_mul (by positivity), Real.sqrt_sq hN'.le, mul_div_mul_left _ _ hN'.ne']
    rw [add_zero] at h9
    exact le_of_tendsto_of_tendsto h10 h9 hlarge
  have hcont : Continuous fun b : ℝ => cdf (gaussianReal 0 1) (b + t) :=
    continuous_cdf.comp (by fun_prop)
  refine le_of_tendsto (hcont.continuousWithinAt (s := Iio a) (x := a)) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact key b hb

/-- The measure of the half-space `⟪v, x⟫ ≤ c`, where `v` is a unit vector, is `Φ c`. -/
theorem stdGaussian_setOf_inner_le {v : E} (hv : ‖v‖ = 1) (c : ℝ) :
    (stdGaussian E).real {x | ⟪v, x⟫ ≤ c} = cdf (gaussianReal 0 1) c := by
  have h1 : (stdGaussian E).map (innerSL ℝ v) = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal, variance_dual_stdGaussian, innerSL_apply_norm, hv,
      integral_strongDual_stdGaussian]
    simp
  rw [cdf_eq_real, ← h1, map_measureReal_apply (innerSL ℝ v).continuous.measurable
    measurableSet_Iic]
  rfl

/-- **Half-spaces have the smallest neighbourhoods.** Let `H` be a half-space `⟪v, x⟫ ≤ c`, where
`v` is a unit vector. If `γ A ≥ γ H`, then `γ A_t ≥ γ H_t` for all `t ≥ 0`. -/
theorem measureReal_cthickening_halfSpace_le {v : E} (hv : ‖v‖ = 1) {c : ℝ} {A : Set E}
    (hA : (stdGaussian E).real {x | ⟪v, x⟫ ≤ c} ≤ (stdGaussian E).real A) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real (cthickening t {x | ⟪v, x⟫ ≤ c}) ≤
      (stdGaussian E).real (cthickening t A) := by
  rw [cthickening_setOf_inner_le hv c ht, stdGaussian_setOf_inner_le hv]
  rw [stdGaussian_setOf_inner_le hv] at hA
  exact cdf_add_le_measureReal_cthickening hA ht

/-- **Concentration of the Gaussian measure** with the best exponent (J. Matoušek, *Lectures on
Discrete Geometry*, Theorem 14.2.2). If `γ A ≥ 1 / 2`, then `1 - γ A_t ≤ exp (-t² / 2) / 2` for all
`t ≥ 0`. -/
theorem measureReal_compl_cthickening_le_exp {A : Set E}
    (hA : 1 / 2 ≤ (stdGaussian E).real A) {t : ℝ} (ht : 0 ≤ t) :
    1 - (stdGaussian E).real (cthickening t A) ≤ Real.exp (-t ^ 2 / 2) / 2 := by
  rw [← cdf_gaussianReal_self 0 (one_ne_zero (α := ℝ≥0))] at hA
  have h1 := cdf_add_le_measureReal_cthickening hA ht
  rw [zero_add] at h1
  linarith [one_sub_cdf_gaussianReal_le ht]

/-- The standard Gaussian measure of a Euclidean space has concentration with the bound
`exp (-t² / 2)`, in every dimension. -/
theorem hasConcentration_stdGaussian_exp :
    HasConcentration (stdGaussian E) fun t => Real.exp (-t ^ 2 / 2) :=
  hasConcentration_of_cthickening (by fun_prop) (by simp) fun A _ hA t ht =>
    (measureReal_compl_cthickening_le_exp hA ht).trans (by linarith [Real.exp_pos (-t ^ 2 / 2)])

end TopComb
