module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TopComb.BrascampLieb.UnitDecompositions
public import TopComb.MeasureConcentration.GaussianProfile
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# The geometric Brascamp–Lieb inequality for projections of rank one

Let `uᵢ` be unit vectors in a Euclidean space `E` and `wᵢ > 0` weights with `∑ wᵢ uᵢ ⊗ uᵢ = 1`.
Then
`∫_E ∏ fᵢ(⟪uᵢ, x⟫) ^ wᵢ dx ≤ ∏ (∫_ℝ fᵢ) ^ wᵢ`
for all measurable functions `fᵢ : ℝ → [0, ∞]`. This is the normalized form of the inequality of
Brascamp and Lieb due to K. Ball.

The proof is F. Barthe's transport argument. Let the functions `fᵢ` first be continuous, positive
and integrable, and let `φᵢ` be the increasing map that transports the density `fᵢ / ∫ fᵢ` to the
density `g` of the standard normal distribution, so that `fᵢ = (∫ fᵢ) g(φᵢ) φᵢ'`. The map
`T x = ∑ wᵢ φᵢ(⟪uᵢ, x⟫) uᵢ` is injective, its derivative `∑ wᵢ φᵢ'(⟪uᵢ, x⟫) uᵢ ⊗ uᵢ` has
determinant at least `∏ φᵢ' ^ wᵢ`, and `‖T x‖² ≤ ∑ wᵢ φᵢ(⟪uᵢ, x⟫)²`. Hence the integrand is at most
`∏ (∫ fᵢ) ^ wᵢ` times the standard Gaussian density at `T x` times the Jacobian of `T`, and the
integral of this product is at most one. Measurable functions are limits almost everywhere of such
functions, with convergence of the integrals, and the lemma of Fatou gives the general case.

## Main result

* `TopComb.IsUnitDecomposition.lintegral_prod_rpow_inner_le`

## References

* H. J. Brascamp, E. H. Lieb, *Best constants in Young's inequality, its converse, and its
  generalization to more than three functions*, Advances in Math. 20 (1976), 151–173
* K. Ball, *Volumes of sections of cubes and related problems*, in: Geometric Aspects of
  Functional Analysis (1987–88), Lecture Notes in Math. 1376 (1989), 251–260
* F. Barthe, *On a reverse form of the Brascamp–Lieb inequality*, Invent. Math. 134 (1998), 335–361
-/

@[expose] public section

open Filter MeasureTheory Module ProbabilityTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace TopComb

/-! ### Transport to the normal distribution -/

/-- A continuous, positive and integrable function `f` on the line is `(∫ f) g(φ) φ'` for an
increasing differentiable function `φ`, where `g` is the density of the standard normal
distribution. -/
theorem exists_transport_to_gaussian {f : ℝ → ℝ} (hc : Continuous f) (hpos : ∀ t, 0 < f t)
    (hi : Integrable f) : ∃ φ φ' : ℝ → ℝ, StrictMono φ ∧ (∀ t, HasDerivAt φ (φ' t) t) ∧
      (∀ t, 0 < φ' t) ∧ ∀ t, f t = (∫ s, f s) * (gaussianPDFReal 0 1 (φ t) * φ' t) := by
  set I := ∫ s, f s
  have hsupp : Function.support f = univ := eq_univ_of_forall fun t ↦ (hpos t).ne'
  have hI : 0 < I := (integral_pos_iff_support_of_nonneg (fun t ↦ (hpos t).le) hi).2
    (by simp [hsupp])
  set F : ℝ → ℝ := fun t ↦ I⁻¹ * ∫ s in Iic t, f s
  have hF (t) : HasDerivAt F (I⁻¹ * f t) t := by
    have h1 : (fun t ↦ ∫ s in Iic t, f s) =
        fun t ↦ (∫ s in Iic (0 : ℝ), f s) + ∫ s in (0 : ℝ)..t, f s := by
      ext t
      rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
      ring
    have h2 : HasDerivAt (fun t ↦ ∫ s in Iic t, f s) (f t) t := by
      rw [h1]
      exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _
    exact h2.const_mul _
  have hF01 (t) : F t ∈ Ioo (0 : ℝ) 1 := by
    have hset {s : Set ℝ} (hs : MeasurableSet s) (h : volume s ≠ 0) : 0 < ∫ x in s, f x := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun t ↦ (hpos t).le) hi.integrableOn, hsupp, univ_inter]
      exact pos_iff_ne_zero.2 h
    have h1 := hset (measurableSet_Iic (a := t)) (by simp)
    have h2 := hset (measurableSet_Ioi (a := t)) (by simp)
    have h3 : (∫ x in Iic t, f x) + ∫ x in Ioi t, f x = I :=
      intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn
    refine ⟨mul_pos (inv_pos.2 hI) h1, ?_⟩
    change I⁻¹ * _ < 1
    rw [inv_mul_lt_iff₀ hI]
    linarith
  let φ : ℝ → ℝ := fun t ↦ (gaussianReal 0 1).quantile (F t)
  let φ' : ℝ → ℝ := fun t ↦ (gaussianProfile (F t))⁻¹ * (I⁻¹ * f t)
  have h1 (t) : HasDerivAt φ (φ' t) t := (hasDerivAt_quantile_gaussianReal (hF01 t)).comp t (hF t)
  have h2 (t) : 0 < φ' t :=
    mul_pos (inv_pos.2 (gaussianProfile_pos _)) (mul_pos (inv_pos.2 hI) (hpos t))
  refine ⟨φ, φ', strictMono_of_deriv_pos fun t ↦ by rw [(h1 t).deriv]; exact h2 t, h1, h2,
    fun t ↦ ?_⟩
  change f t = I * (gaussianProfile (F t) * φ' t)
  rw [mul_inv_cancel_left₀ (gaussianProfile_ne_zero _), mul_inv_cancel_left₀ hI.ne']

/-! ### Continuous positive functions -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  {u : ι → E} {w : ι → ℝ}

/-- The map `x ↦ ∑ wᵢ φᵢ(⟪uᵢ, x⟫) uᵢ` is injective for increasing functions `φᵢ`. -/
private theorem IsUnitDecomposition.injective_sum_comp (h : IsUnitDecomposition u w)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, StrictMono (φ i)) :
    Function.Injective fun x ↦ ∑ i, (w i * φ i ⟪u i, x⟫) • u i := by
  intro x y hxy
  have h1 : ∑ i, w i * ((φ i ⟪u i, x⟫ - φ i ⟪u i, y⟫) * (⟪u i, x⟫ - ⟪u i, y⟫)) = 0 := by
    have h2 := congrArg (fun z ↦ ⟪z, x - y⟫) (sub_eq_zero.2 hxy)
    simp only [← Finset.sum_sub_distrib, ← sub_smul, sum_inner, real_inner_smul_left,
      inner_zero_left, inner_sub_right, sub_self] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 (i) : 0 ≤ (φ i ⟪u i, x⟫ - φ i ⟪u i, y⟫) * (⟪u i, x⟫ - ⟪u i, y⟫) := by
    rcases le_total ⟪u i, x⟫ ⟪u i, y⟫ with h3 | h3
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 ((hφ i).monotone h3)) (sub_nonpos.2 h3)
    · exact mul_nonneg (sub_nonneg.2 ((hφ i).monotone h3)) (sub_nonneg.2 h3)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (h.pos i).le (h2 i)] at h1
  have h3 (i) : ⟪u i, x⟫ = ⟪u i, y⟫ := by
    rcases mul_eq_zero.1 ((mul_eq_zero.1 (h1 i (Finset.mem_univ i))).resolve_left (h.pos i).ne')
      with h4 | h4
    · exact (hφ i).injective (sub_eq_zero.1 h4)
    · exact sub_eq_zero.1 h4
  rw [← h.sum_inner_smul x, ← h.sum_inner_smul y]
  simp only [h3]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The inequality for continuous, positive and integrable functions. -/
private theorem IsUnitDecomposition.lintegral_le_of_continuous (h : IsUnitDecomposition u w)
    {f : ι → ℝ → ℝ} (hc : ∀ i, Continuous (f i)) (hpos : ∀ i t, 0 < f i t)
    (hi : ∀ i, Integrable (f i)) :
    ∫⁻ x : E, ENNReal.ofReal (∏ i, f i ⟪u i, x⟫ ^ w i) ≤
      ENNReal.ofReal (∏ i, (∫ t, f i t) ^ w i) := by
  choose φ φ' hφ hd hφ' hf using fun i ↦ exists_transport_to_gaussian (hc i) (hpos i) (hi i)
  let n := finrank ℝ E
  let T : E → E := fun x ↦ ∑ i, (w i * φ i ⟪u i, x⟫) • u i
  let D : E → E →L[ℝ] E := fun x ↦ weightedProjectionSum u w fun i ↦ φ' i ⟪u i, x⟫
  have hT (x) : HasFDerivAt T (D x) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have h1 : HasFDerivAt (fun x : E ↦ ⟪u i, x⟫) (innerSL ℝ (u i)) x :=
      (innerSL ℝ (u i)).hasFDerivAt
    have h2 := (((hd i _).comp_hasFDerivAt x h1).const_mul (w i)).smul_const (u i)
    refine h2.congr_fderiv ?_
    ext y
    simp [mul_smul]
  let G : E → ℝ := fun y ↦ (√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(1 / 2) * ‖y‖ ^ 2)
  have hGint : ∫⁻ y, ENNReal.ofReal (G y) = 1 := by
    have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (one_half_pos (α := ℝ))
    have h2 : Real.pi / (1 / 2) = 2 * Real.pi := by ring
    have h3 : ((2 * Real.pi) ^ ((finrank ℝ E : ℝ) / 2) : ℝ) = √(2 * Real.pi) ^ n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    have h4 : Integrable fun y : E ↦ Real.exp (-(1 / 2) * ‖y‖ ^ 2) := by
      refine Integrable.of_integral_ne_zero ?_
      rw [h1, h2, h3]
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (h4.const_mul _)
      (Eventually.of_forall fun y ↦ by positivity), integral_const_mul, h1, h2, h3, inv_pow,
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hI (i) : 0 ≤ ∫ t, f i t := integral_nonneg fun t ↦ (hpos i t).le
  have key (x) : ∏ i, f i ⟪u i, x⟫ ^ w i ≤
      (∏ i, (∫ t, f i t) ^ w i) * (|(D x).det| * G (T x)) := by
    have h1 : ∏ i, f i ⟪u i, x⟫ ^ w i = (∏ i, (∫ t, f i t) ^ w i) *
        ((∏ i, φ' i ⟪u i, x⟫ ^ w i) * ∏ i, gaussianPDFReal 0 1 (φ i ⟪u i, x⟫) ^ w i) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [hf i]
      rw [Real.mul_rpow (hI i) (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hφ' i _).le),
        Real.mul_rpow (gaussianPDFReal_nonneg _ _ _) (hφ' i _).le, mul_comm (_ ^ w i) (_ ^ w i)]
    have h2 : ∏ i, gaussianPDFReal 0 1 (φ i ⟪u i, x⟫) ^ w i ≤ G (T x) := by
      have h3 (i) : gaussianPDFReal 0 1 (φ i ⟪u i, x⟫) ^ w i =
          (√(2 * Real.pi))⁻¹ ^ w i * Real.exp (-(1 / 2) * (w i * φ i ⟪u i, x⟫ ^ 2)) := by
        rw [gaussianPDFReal, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2
        · simp
        · simp only [sub_zero, NNReal.coe_one]
          ring
      simp only [h3]
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (by positivity), h.sum_weights,
        Real.rpow_natCast, ← Real.exp_sum, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have := h.norm_sum_smul_sq_le fun i ↦ φ i ⟪u i, x⟫
      change ‖T x‖ ^ 2 ≤ _ at this
      linarith
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hI i) _)
    refine mul_le_mul ((h.prod_rpow_le_det fun i ↦ hφ' i _).trans (le_abs_self _)) h2
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (gaussianPDFReal_nonneg _ _ _) _)
      (abs_nonneg _)
  calc ∫⁻ x : E, ENNReal.ofReal (∏ i, f i ⟪u i, x⟫ ^ w i)
      ≤ ∫⁻ x : E, ENNReal.ofReal (∏ i, (∫ t, f i t) ^ w i) *
          (ENNReal.ofReal |(D x).det| * ENNReal.ofReal (G (T x))) := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul
          (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hI i) _)]
        exact ENNReal.ofReal_le_ofReal (key x)
    _ = ENNReal.ofReal (∏ i, (∫ t, f i t) ^ w i) *
          ∫⁻ y in T '' univ, ENNReal.ofReal (G y) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ
            (fun x _ ↦ (hT x).hasFDerivWithinAt) (h.injective_sum_comp hφ).injOn,
          Measure.restrict_univ]
    _ ≤ ENNReal.ofReal (∏ i, (∫ t, f i t) ^ w i) * 1 := by
        gcongr
        exact (setLIntegral_le_lintegral _ _).trans hGint.le
    _ = _ := mul_one _

/-! ### Measurable functions -/

/-- An integrable function `f ≥ 0` on the line is the limit almost everywhere of continuous,
positive and integrable functions whose integrals tend to the integral of `f`. -/
private theorem exists_seq_continuous_pos_tendsto {f : ℝ → ℝ} (hf : Integrable f)
    (h0 : ∀ t, 0 ≤ f t) : ∃ g : ℕ → ℝ → ℝ, (∀ k, Continuous (g k)) ∧ (∀ k t, 0 < g k t) ∧
      (∀ k, Integrable (g k)) ∧ Tendsto (fun k ↦ ∫ t, g k t) atTop (𝓝 (∫ t, f t)) ∧
      ∀ᵐ t, Tendsto (fun k ↦ g k t) atTop (𝓝 (f t)) := by
  have hγc : Continuous (gaussianPDFReal 0 1) :=
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_gaussianPDFReal_zero_one t).continuousAt
  have hγi : Integrable (gaussianPDFReal 0 1) := integrable_gaussianPDFReal 0 1
  have key (k : ℕ) : ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, 0 < g t) ∧ Integrable g ∧
      ∫ t, ‖g t - f t‖ ≤ 2 * (1 / (k + 1 : ℝ)) := by
    have hk : (0 : ℝ) < 1 / (k + 1) := by positivity
    obtain ⟨g, -, h1, h2, h3⟩ := hf.exists_hasCompactSupport_integral_sub_le hk
    refine ⟨fun t ↦ |g t| + 1 / (k + 1) * gaussianPDFReal 0 1 t, by fun_prop, fun t ↦
      add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos hk (gaussianPDFReal_pos 0 1 t one_ne_zero)),
      h3.abs.add (hγi.const_mul _), ?_⟩
    have h4 : ∫ t, (‖f t - g t‖ + 1 / (k + 1) * gaussianPDFReal 0 1 t) ≤
        2 * (1 / (k + 1 : ℝ)) := by
      rw [integral_add (f := fun t ↦ ‖f t - g t‖) (hf.sub h3).norm (hγi.const_mul _),
        integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
      linarith
    refine (integral_mono (((h3.abs.add (hγi.const_mul _)).sub hf).norm)
      ((hf.sub h3).norm.add (hγi.const_mul _)) fun t ↦ ?_).trans h4
    have h5 : 0 ≤ 1 / (k + 1 : ℝ) * gaussianPDFReal 0 1 t :=
      mul_nonneg hk.le (gaussianPDFReal_nonneg 0 1 t)
    have h6 : |(|g t| - f t)| ≤ |f t - g t| := by
      rw [← abs_of_nonneg (h0 t), abs_sub_comm (|f t|), abs_of_nonneg (h0 t)]
      simpa [abs_of_nonneg (h0 t)] using abs_abs_sub_abs_le (g t) (f t)
    change |(|g t| + 1 / (k + 1) * gaussianPDFReal 0 1 t - f t)| ≤
      |f t - g t| + 1 / (k + 1) * gaussianPDFReal 0 1 t
    calc |(|g t| + 1 / (k + 1) * gaussianPDFReal 0 1 t - f t)|
        = |(|g t| - f t) + 1 / (k + 1) * gaussianPDFReal 0 1 t| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_of_nonneg h5]; gcongr)
  choose g hgc hgp hgi hgle using key
  have hlim : Tendsto (fun k ↦ ∫ t, ‖g k t - f t‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ integral_nonneg fun t ↦ norm_nonneg _) hgle ?_
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  have hL1 : Tendsto (fun k ↦ eLpNorm (g k - f) 1 volume) atTop (𝓝 0) := by
    have h1 (k) : eLpNorm (g k - f) 1 volume = ENNReal.ofReal (∫ t, ‖g k t - f t‖) := by
      rw [eLpNorm_one_eq_lintegral_eNorm ((hgi k).sub hf).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm ((hgi k).sub hf)]
      rfl
    simp only [h1]
    simpa using ENNReal.tendsto_ofReal hlim
  have hint : Tendsto (fun k ↦ ∫ t, g k t) atTop (𝓝 (∫ t, f t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hlim
    rw [← integral_sub (hgi k) hf]
    exact norm_integral_le_integral_norm _
  obtain ⟨ns, hns, h1⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (f := g) (g := f) (l := atTop) hL1).exists_seq_tendsto_ae
  exact ⟨fun k ↦ g (ns k), fun k ↦ hgc _, fun k ↦ hgp _, fun k ↦ hgi _,
    hint.comp hns.tendsto_atTop, h1⟩

/-- A property that holds almost everywhere on the line holds for `⟪v, x⟫`, almost everywhere in
`x`. -/
private theorem ae_inner_of_ae {v : E} (hv : v ≠ 0) {p : ℝ → Prop} (hp : ∀ᵐ t, p t) :
    ∀ᵐ x : E, p ⟪v, x⟫ := by
  have hsurj : Function.Surjective (innerₗ E v) := fun t ↦
    ⟨(t / ‖v‖ ^ 2) • v, by
      change ⟪v, _⟫ = t
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))]⟩
  obtain ⟨s, hs, hsm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have h1 := (ae_comp_linearMap_mem_iff (innerₗ E v) (volume : Measure E) (volume : Measure ℝ)
    hsurj hsm.compl).2 (measure_eq_zero_iff_ae_notMem.1 h0)
  filter_upwards [h1] with x hx
  by_contra h2
  exact hx (hs h2)

/-- **The geometric Brascamp–Lieb inequality** for projections of rank one. If `uᵢ` are unit
vectors in a Euclidean space `E` and `wᵢ > 0` are weights with `∑ wᵢ uᵢ ⊗ uᵢ = 1`, then
`∫_E ∏ fᵢ(⟪uᵢ, x⟫) ^ wᵢ dx ≤ ∏ (∫_ℝ fᵢ) ^ wᵢ` for all measurable functions `fᵢ ≥ 0`. -/
theorem IsUnitDecomposition.lintegral_prod_rpow_inner_le (h : IsUnitDecomposition u w)
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : E, ∏ i, f i ⟪u i, x⟫ ^ w i ≤ ∏ i, (∫⁻ t, f i t) ^ w i := by
  have hu (i) : u i ≠ 0 := norm_ne_zero_iff.1 (by rw [h.norm_eq_one]; exact one_ne_zero)
  -- one of the functions vanishes almost everywhere
  by_cases h0 : ∃ i, ∫⁻ t, f i t = 0
  · obtain ⟨i, hi⟩ := h0
    have h1 := ae_inner_of_ae (hu i) ((lintegral_eq_zero_iff (hf i)).1 hi)
    have h2 : ∫⁻ x : E, ∏ i, f i ⟪u i, x⟫ ^ w i = 0 := by
      rw [← lintegral_zero (μ := (volume : Measure E))]
      refine lintegral_congr_ae ?_
      filter_upwards [h1] with x hx
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [hx, Pi.zero_apply, ENNReal.zero_rpow_of_pos (h.pos i)]
    rw [h2]
    exact zero_le
  push Not at h0
  -- one of the integrals is infinite
  by_cases htop : ∃ i, ∫⁻ t, f i t = ∞
  · obtain ⟨i, hi⟩ := htop
    have h1 : ∏ i, (∫⁻ t, f i t) ^ w i = ∞ := by
      refine WithTop.prod_eq_top (Finset.mem_univ i) ?_ fun j _ ↦ ?_
      · rw [hi, ENNReal.top_rpow_of_pos (h.pos i)]
        rfl
      · exact fun h2 ↦ h0 j ((ENNReal.rpow_eq_zero_iff_of_pos (h.pos j)).1 h2)
    rw [h1]
    exact le_top
  push Not at htop
  have hfin (i) : ∀ᵐ t, f i t < ∞ := ae_lt_top (hf i) (htop i)
  have hint (i) : Integrable fun t ↦ (f i t).toReal :=
    integrable_toReal_of_lintegral_ne_top (hf i).aemeasurable (htop i)
  choose g hgc hgp hgi hgI hgae using fun i ↦
    exists_seq_continuous_pos_tendsto (hint i) fun t ↦ ENNReal.toReal_nonneg
  have h1 : ∀ᵐ x : E, Tendsto (fun k ↦ ENNReal.ofReal (∏ i, g i k ⟪u i, x⟫ ^ w i)) atTop
      (𝓝 (∏ i, f i ⟪u i, x⟫ ^ w i)) := by
    filter_upwards [eventually_all.2 fun i ↦ ae_inner_of_ae (hu i) (hgae i),
      eventually_all.2 fun i ↦ ae_inner_of_ae (hu i) (hfin i)] with x hx hx'
    have h2 : ∏ i, f i ⟪u i, x⟫ ^ w i = ENNReal.ofReal (∏ i, (f i ⟪u i, x⟫).toReal ^ w i) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (h.pos i).le,
        ENNReal.ofReal_toReal (hx' i).ne]
    rw [h2]
    exact ENNReal.tendsto_ofReal (tendsto_finsetProd _ fun i _ ↦
      (hx i).rpow_const (Or.inr (h.pos i).le))
  have h2 : Tendsto (fun k ↦ ENNReal.ofReal (∏ i, (∫ t, g i k t) ^ w i)) atTop
      (𝓝 (∏ i, (∫⁻ t, f i t) ^ w i)) := by
    have h3 : ∏ i, (∫⁻ t, f i t) ^ w i = ENNReal.ofReal (∏ i, (∫ t, (f i t).toReal) ^ w i) := by
      have h4 (i) : 0 ≤ ∫ t, (f i t).toReal := integral_nonneg fun t ↦ ENNReal.toReal_nonneg
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg (h4 i) _]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (h4 i) (h.pos i).le,
        integral_toReal (hf i).aemeasurable (hfin i), ENNReal.ofReal_toReal (htop i)]
    rw [h3]
    exact ENNReal.tendsto_ofReal (tendsto_finsetProd _ fun i _ ↦
      (hgI i).rpow_const (Or.inr (h.pos i).le))
  calc ∫⁻ x : E, ∏ i, f i ⟪u i, x⟫ ^ w i
      = ∫⁻ x : E, liminf (fun k ↦ ENNReal.ofReal (∏ i, g i k ⟪u i, x⟫ ^ w i)) atTop :=
        lintegral_congr_ae (h1.mono fun x hx ↦ hx.liminf_eq.symm)
    _ ≤ liminf (fun k ↦ ∫⁻ x : E, ENNReal.ofReal (∏ i, g i k ⟪u i, x⟫ ^ w i)) atTop := by
        refine lintegral_liminf_le fun k ↦ (Finset.measurable_prod _ fun i _ ↦ ?_).ennreal_ofReal
        exact ((hgc i k).measurable.comp (by fun_prop)).pow_const _
    _ ≤ liminf (fun k ↦ ENNReal.ofReal (∏ i, (∫ t, g i k t) ^ w i)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k ↦
          h.lintegral_le_of_continuous (fun i ↦ hgc i k) (fun i ↦ hgp i k) fun i ↦ hgi i k)
    _ = _ := h2.liminf_eq

end TopComb
