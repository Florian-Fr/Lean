module

public import ZeroMeanRoots.TrigMoments
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Convex.Integral
public import TauCeti.Analysis.Complex.Herglotz
public import TauCeti.Analysis.Complex.Poisson.Series

/-!
# Fourier constants of positive harmonic functions

C. Carathéodory, *Über den Variabilitätsbereich der Fourier'schen Konstanten von positiven
harmonischen Funktionen*, Rend. Circ. Mat. Palermo 32 (1911), 193–217, considers the positive
harmonic functions
`u = 1/2 + ∑_k r^k (a_k cos kθ + b_k sin kθ)`
on the open unit disk. The points `(a_1, b_1, …, a_d, b_d)` form the convex hull of the
trigonometric moment curve, and a point of its boundary belongs to exactly one such function, which
is a combination of at most `d` Poisson kernels. The same holds for the trigonometric moments of
probability measures on the circle. The circle is parametrized by turns, as in
`ZeroMeanRoots.TrigMoments`.

## Main results

* `ZeroMeanRoots.mem_trigMomentBody_iff_exists_measure`, `ZeroMeanRoots.measure_eq_of_frontier`:
  probability measures.
* `ZeroMeanRoots.mem_trigMomentBody_iff_exists_harmonic`,
  `ZeroMeanRoots.exists_eq_sum_poissonKernel_of_frontier`: positive harmonic functions.

The representation of a positive harmonic function by a measure is G. Herglotz's theorem.
-/

@[expose] public section

noncomputable section

namespace ZeroMeanRoots

open TopComb.Circle Set Real MeasureTheory Metric InnerProductSpace
open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ### Moments of measures on the circle -/

/-- The function `cos(2π(k + 1)x)` on the circle. -/
def cosTurn (k : ℕ) (x : S1) : ℝ := ((AddCircle.toCircle x : ℂ) ^ (k + 1)).re

/-- The function `sin(2π(k + 1)x)` on the circle. -/
def sinTurn (k : ℕ) (x : S1) : ℝ := ((AddCircle.toCircle x : ℂ) ^ (k + 1)).im

theorem continuous_toCircle_coe : Continuous fun x : S1 => (AddCircle.toCircle x : ℂ) :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

@[fun_prop]
theorem continuous_cosTurn (k : ℕ) : Continuous (cosTurn k) :=
  Complex.continuous_re.comp (continuous_toCircle_coe.pow _)

@[fun_prop]
theorem continuous_sinTurn (k : ℕ) : Continuous (sinTurn k) :=
  Complex.continuous_im.comp (continuous_toCircle_coe.pow _)

/-- The vector `(a_0, b_0, …, a_{d-1}, b_{d-1})`. -/
def fourierVector (d : ℕ) (a b : ℕ → ℝ) : V (2 * d) :=
  WithLp.toLp 2 fun i => if i.val % 2 = 0 then a (i.val / 2) else b (i.val / 2)

theorem trigMoment_eq_fourierVector (d : ℕ) (x : S1) :
    trigMoment d x = fourierVector d (fun k => cosTurn k x) fun k => sinTurn k x := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    have h : ∀ k : ℕ, ((AddCircle.toCircle (t : S1) : ℂ)) ^ (k + 1) =
        Complex.exp ((2 * π * (k + 1 : ℕ) * t : ℝ) * Complex.I) := fun k => by
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    refine (trigMoment_coe d t).trans ?_
    ext i
    simp only [trigMomentCurve, fourierVector, cosTurn, sinTurn]
    erw [h]
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

variable {μ : Measure S1} [IsProbabilityMeasure μ]

theorem integrable_of_continuous {E : Type*} [NormedAddCommGroup E] {f : S1 → E}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The moment vector of a probability measure on the circle. -/
theorem integral_trigMoment (μ : Measure S1) [IsProbabilityMeasure μ] (d : ℕ) :
    ∫ x, trigMoment d x ∂μ =
      fourierVector d (fun k => ∫ x, cosTurn k x ∂μ) fun k => ∫ x, sinTurn k x ∂μ := by
  ext i
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (integrable_of_continuous (μ := μ) (trigMoment d).continuous)
  refine h.symm.trans ?_
  change ∫ x, trigMoment d x i ∂μ = _
  simp only [trigMoment_eq_fourierVector, fourierVector]
  split_ifs <;> rfl

theorem integral_trigMoment_mem (d : ℕ) : ∫ x, trigMoment d x ∂μ ∈ trigMomentBody d := by
  have hclosed : IsClosed (trigMomentBody d) :=
    (isCompact_convexHull_V (isCompact_range (trigMoment d).continuous)).isClosed
  exact (convex_convexHull ℝ _).integral_mem hclosed
    (ae_of_all _ fun x => subset_convexHull ℝ _ (mem_range_self x))
    (integrable_of_continuous (trigMoment d).continuous)

/-- The measure `∑ w_x δ_x`. -/
def atomicMeasure (w : S1 →₀ ℝ) : Measure S1 :=
  ∑ x ∈ w.support, ENNReal.ofReal (w x) • Measure.dirac x

theorem integral_atomicMeasure {w : S1 →₀ ℝ} (h0 : ∀ x, 0 ≤ w x) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : S1 → E} (hf : Continuous f) :
    ∫ x, f x ∂(atomicMeasure w) = ∑ x ∈ w.support, w x • f x := by
  have hint : ∀ x, Integrable f (Measure.dirac x) := fun x => integrable_of_continuous hf
  rw [atomicMeasure, integral_finsetSum_measure fun x _ =>
    (hint x).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (h0 x)]

variable {y : V (2 * d)} {w : S1 →₀ ℝ}

theorem RepresentsTrigMoments.isProbabilityMeasure (hw : RepresentsTrigMoments w y) :
    IsProbabilityMeasure (atomicMeasure w) := by
  refine ⟨?_⟩
  rw [atomicMeasure, sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hw.nonneg x, hw.mass, ENNReal.ofReal_one]

theorem RepresentsTrigMoments.integral (hw : RepresentsTrigMoments w y) :
    ∫ x, trigMoment d x ∂(atomicMeasure w) = y := by
  rw [integral_atomicMeasure hw.nonneg (trigMoment d).continuous, hw.moment]

/-- **Trigonometric moments of probability measures**, after C. Carathéodory (1911). The moment
vectors `(∫ cos 2πx dμ, ∫ sin 2πx dμ, …, ∫ cos 2πdx dμ, ∫ sin 2πdx dμ)` of the probability measures
on the circle form the convex hull of the trigonometric moment curve. -/
theorem mem_trigMomentBody_iff_exists_measure (hd : 1 ≤ d) :
    y ∈ trigMomentBody d ↔
      ∃ μ : Measure S1, IsProbabilityMeasure μ ∧ ∫ x, trigMoment d x ∂μ = y := by
  constructor
  · intro hy
    obtain ⟨w, hw, -⟩ := trig_quadrature hd hy
    exact ⟨atomicMeasure w, hw.isProbabilityMeasure, hw.integral⟩
  · rintro ⟨μ, hμ, rfl⟩
    exact integral_trigMoment_mem d

/-- A probability measure whose moment vector is represented by a finitely supported probability
with at most `d` atoms is that finitely supported probability. -/
theorem RepresentsTrigMoments.eq_atomicMeasure (hw : RepresentsTrigMoments w y)
    (hs : w.support.card ≤ d) (hμ : ∫ x, trigMoment d x ∂μ = y) : μ = atomicMeasure w := by
  classical
  obtain ⟨c, z, h⟩ := trigMoment_exposing w.support hs
  have hy : c + ⟪z, y⟫ = 0 := by
    rw [← hw.average c z]
    exact Finset.sum_eq_zero fun x hx => by rw [(h x).2.mpr hx, mul_zero]
  have hcont : Continuous fun x : S1 => c + ⟪z, trigMoment d x⟫ :=
    continuous_const.add (continuous_const.inner (trigMoment d).continuous)
  have hint : ∫ x, (c + ⟪z, trigMoment d x⟫) ∂μ = 0 := by
    have hi := integrable_of_continuous (μ := μ) (trigMoment d).continuous
    have hi' : Integrable (fun x => ⟪z, trigMoment d x⟫) μ := (innerSL ℝ z).integrable_comp hi
    rw [integral_add (integrable_const c) hi', integral_const, probReal_univ,
      one_smul]
    exact (congrArg (c + ·) ((innerSL ℝ z).integral_comp_comm hi)).trans (by rw [hμ]; exact hy)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => (h x).1)
    (integrable_of_continuous hcont)).mp hint
  -- the measure is concentrated on the support of `w`
  have hnull : μ (w.support : Set S1)ᶜ = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hae)
    exact fun h0 => hx (Finset.mem_coe.mpr ((h x).2.mp h0))
  have hsum : μ = ∑ x ∈ w.support, μ {x} • Measure.dirac x := by
    refine Measure.ext fun A hA => ?_
    rw [sum_apply, ← measure_inter_add_sdiff A w.support.measurableSet,
      measure_mono_null (Set.sdiff_subset_compl A _) hnull, add_zero,
      show A ∩ (w.support : Set S1) = ⋃ x ∈ w.support.filter (· ∈ A), {x} by ext x; simp [and_comm],
      measure_biUnion_finset (fun x _ x' _ hne => by simpa using hne)
        fun x _ => measurableSet_singleton x, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ A <;> simp [Measure.dirac_apply' x hA, hx]
  let v : S1 →₀ ℝ := Finsupp.onFinset w.support
    (fun x => if x ∈ w.support then μ.real {x} else 0) fun x hx => by
      by_contra h0
      simp [h0] at hx
  have hvx : ∀ x ∈ w.support, v x = μ.real {x} := fun x hx => by
    rw [Finsupp.onFinset_apply, ite_eq_left hx]
  have hvsub : v.support ⊆ w.support := Finsupp.support_onFinset_subset
  have hμv : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : S1 → E},
      Continuous f → ∫ x, f x ∂μ = ∑ x ∈ v.support, v x • f x := by
    intro E _ _ _ f hf
    rw [hsum, integral_finsetSum_measure fun x _ =>
      (integrable_of_continuous hf).smul_measure (measure_ne_top μ _),
      Finset.sum_subset hvsub fun x _ hx => by rw [Finsupp.notMem_support_iff.mp hx, zero_smul]]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [integral_smul_measure, integral_dirac, hvx x hx]
    rfl
  have hv : RepresentsTrigMoments v y := by
    refine ⟨fun x => ?_, ?_, ?_⟩
    · by_cases hx : x ∈ w.support
      · rw [hvx x hx]
        exact measureReal_nonneg
      · rw [Finsupp.notMem_support_iff.mp fun h' => hx (hvsub h')]
    · have := hμv (f := fun _ => (1 : ℝ)) continuous_const
      simpa using this.symm
    · rw [← hμv (trigMoment d).continuous, hμ]
  have hvw := boundary_unique hw hs hv
  rw [hsum, atomicMeasure]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hvw, hvx x hx, ofReal_measureReal]

/-- **Uniqueness on the boundary for measures**, after C. Carathéodory (1911). A boundary point of
the convex hull of the trigonometric moment curve is the moment vector of exactly one probability
measure on the circle, and this measure has at most `d` atoms and no other part. -/
theorem measure_eq_of_frontier (hd : 1 ≤ d) (hy : y ∈ frontier (trigMomentBody d)) :
    ∃ w : S1 →₀ ℝ, RepresentsTrigMoments w y ∧ w.support.card ≤ d ∧
      ∀ μ : Measure S1, IsProbabilityMeasure μ →
        (∫ x, trigMoment d x ∂μ = y ↔ μ = atomicMeasure w) := by
  obtain ⟨w, hw, hs⟩ := boundary_support hd hy
  refine ⟨w, hw, hs, fun μ _ => ⟨fun h => hw.eq_atomicMeasure hs h, ?_⟩⟩
  rintro rfl
  exact hw.integral

/-! ### Positive harmonic functions -/

/-- A positive harmonic function on the open unit disk with value `1/2` at the center. -/
structure IsPositiveHarmonic (u : ℂ → ℝ) : Prop where
  harmonic : HarmonicOnNhd u (ball 0 1)
  pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < u z
  zero : u 0 = 1 / 2

/-- The expansion `u(re^{iθ}) = 1/2 + ∑_{k ≥ 1} r^k (a_k cos kθ + b_k sin kθ)` on the open unit
disk; the constants `a_k` and `b_k` are the terms `k - 1` of the sequences `a` and `b`. -/
def HasFourierConstants (u : ℂ → ℝ) (a b : ℕ → ℝ) : Prop :=
  ∀ z ∈ ball (0 : ℂ) 1,
    HasSum (fun k => a k * (z ^ (k + 1)).re + b k * (z ^ (k + 1)).im) (u z - 1 / 2)

/-- The function `z ↦ 1/2 ∫ P(z, x) dμ(x)` with the Poisson kernel `P`. -/
def halfPoisson (μ : Measure S1) (z : ℂ) : ℝ :=
  1 / 2 * ∫ x, poissonKernel 0 z (AddCircle.toCircle x) ∂μ

theorem poissonKernel_toCircle_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : S1) :
    (1 - ‖z‖) / (1 + ‖z‖) ≤ poissonKernel 0 z (AddCircle.toCircle x) := by
  have h := le_re_herglotzRieszKernel (c := 0) (R := 1) (z := (AddCircle.toCircle x : ℂ))
    (by simp) hz
  rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def]
  simpa using h

theorem continuous_herglotz_toCircle {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Continuous fun x : S1 =>
      ((AddCircle.toCircle x : ℂ) + z) / ((AddCircle.toCircle x : ℂ) - z) := by
  refine (continuous_toCircle_coe.add continuous_const).div
    (continuous_toCircle_coe.sub continuous_const) fun x h => ?_
  have h1 : ‖z‖ = 1 := by rw [← sub_eq_zero.mp h]; exact Circle.norm_coe _
  rw [mem_ball_zero_iff, h1] at hz
  exact lt_irrefl _ hz

theorem poissonKernel_toCircle (z : ℂ) (x : S1) : poissonKernel 0 z (AddCircle.toCircle x) =
    (((AddCircle.toCircle x : ℂ) + z) / ((AddCircle.toCircle x : ℂ) - z)).re := by
  rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def,
    sub_zero, sub_zero]

theorem continuous_poissonKernel_toCircle {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Continuous fun x : S1 => poissonKernel 0 z (AddCircle.toCircle x) := by
  simp only [poissonKernel_toCircle]
  exact Complex.continuous_re.comp (continuous_herglotz_toCircle hz)

omit [IsProbabilityMeasure μ] in
/-- The Poisson integral is half the real part of the Herglotz transform. -/
theorem halfPoisson_eq [IsFiniteMeasure μ] {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    halfPoisson μ z = 1 / 2 * ((μ.map AddCircle.toCircle).herglotzTransform z).re := by
  have hc := continuous_herglotz_toCircle hz
  have hm : AEMeasurable (AddCircle.toCircle : S1 → Circle) μ :=
    AddCircle.continuous_toCircle.measurable.aemeasurable
  have hK : Continuous fun ζ : Circle => ((ζ : ℂ) + z) / ((ζ : ℂ) - z) := by
    refine (continuous_subtype_val.add continuous_const).div
      (continuous_subtype_val.sub continuous_const) fun x h => ?_
    have h1 : ‖z‖ = 1 := by rw [← sub_eq_zero.mp h]; exact Circle.norm_coe x
    rw [mem_ball_zero_iff, h1] at hz
    exact lt_irrefl _ hz
  rw [halfPoisson, Measure.herglotzTransform_def, integral_map hm hK.aestronglyMeasurable]
  congr 1
  have hint : Integrable (fun x : S1 =>
      ((AddCircle.toCircle x : ℂ) + z) / ((AddCircle.toCircle x : ℂ) - z)) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  exact integral_congr_ae (ae_of_all _ fun x => poissonKernel_toCircle z x)

theorem isPositiveHarmonic_halfPoisson (μ : Measure S1) [IsProbabilityMeasure μ] :
    IsPositiveHarmonic (halfPoisson μ) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, ?_⟩
  · have h := AnalyticAt.harmonicAt_re (((Measure.differentiableOn_herglotzTransform
      (μ.map AddCircle.toCircle)).const_mul ((1 / 2 : ℝ) : ℂ)).analyticAt
        (isOpen_ball.mem_nhds hz))
    refine (harmonicAt_congr_nhds ?_).mpr h
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [halfPoisson_eq hw, Complex.re_ofReal_mul]
  · have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h := integral_mono (μ := μ) (integrable_const ((1 - ‖z‖) / (1 + ‖z‖)))
      (integrable_of_continuous (continuous_poissonKernel_toCircle hz))
      fun x => poissonKernel_toCircle_pos hz x
    rw [integral_const, probReal_univ, one_smul] at h
    have h0 : 0 < (1 - ‖z‖) / (1 + ‖z‖) := div_pos (by linarith) (by positivity)
    exact mul_pos (by norm_num) (h0.trans_le h)
  · have h : ∀ x : S1, poissonKernel 0 0 (AddCircle.toCircle x) = 1 := fun x => by
      simp [poissonKernel_def]
    simp [halfPoisson, h]

/-- The Fourier constants of a Poisson integral are the moments of the measure. -/
theorem hasFourierConstants_halfPoisson (μ : Measure S1) [IsProbabilityMeasure μ] :
    HasFourierConstants (halfPoisson μ) (fun k => ∫ x, cosTurn k x ∂μ)
      fun k => ∫ x, sinTurn k x ∂μ := by
  intro z hz
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let F : ℕ → S1 → ℝ := fun k x =>
    2 * ((z ^ (k + 1)).re * cosTurn k x + (z ^ (k + 1)).im * sinTurn k x)
  have hF : ∀ k x, F k x = 2 * ((z / (AddCircle.toCircle x : ℂ)) ^ (k + 1)).re := by
    intro k x
    have h1 : (AddCircle.toCircle x : ℂ)⁻¹ = (starRingEnd ℂ) (AddCircle.toCircle x) := by
      rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
    rw [div_eq_mul_inv, mul_pow, h1, ← map_pow, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    simp only [F, cosTurn, sinTurn]
    ring
  have hFc : ∀ k, Continuous (F k) := fun k => by fun_prop
  have hsum : ∀ x, HasSum (fun k => F k x) (poissonKernel 0 z (AddCircle.toCircle x) - 1) := by
    intro x
    have h := TauCeti.hasSum_poissonKernel (c := 0) (w := z) (z := (AddCircle.toCircle x : ℂ))
      (by simpa using hz')
    simp only [sub_zero] at h
    simpa only [hF] using h
  have hbound : ∀ k x, ‖F k x‖ ≤ 2 * ‖z‖ ^ (k + 1) := by
    intro k x
    rw [hF, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans_eq ?_) zero_le_two
    rw [norm_pow, norm_div, Circle.norm_coe, div_one]
  have hsm : Summable fun k => ∫ x, ‖F k x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _) (fun k => ?_)
      (((summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (norm_nonneg z) hz')).mul_left 2)
    have h := integral_mono (μ := μ) (integrable_of_continuous (hFc k).norm)
      (integrable_const (2 * ‖z‖ ^ (k + 1))) (hbound k)
    rwa [integral_const, probReal_univ, one_smul] at h
  have h := hasSum_integral_of_summable_integral_norm
    (fun k => integrable_of_continuous (μ := μ) (hFc k)) hsm
  have h2 : ∫ x, ∑' k, F k x ∂μ = 2 * (halfPoisson μ z - 1 / 2) := by
    simp only [fun x => (hsum x).tsum_eq]
    rw [integral_sub (integrable_of_continuous (continuous_poissonKernel_toCircle hz))
      (integrable_const 1), integral_const, probReal_univ, one_smul, halfPoisson]
    ring
  rw [h2] at h
  have h3 := h.mul_left (1 / 2)
  rw [← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul] at h3
  convert h3 using 1
  funext k
  rw [integral_const_mul, integral_add
    ((integrable_of_continuous (continuous_cosTurn k)).const_mul _)
    ((integrable_of_continuous (continuous_sinTurn k)).const_mul _), integral_const_mul,
    integral_const_mul]
  ring

/-- **Herglotz's theorem** for positive harmonic functions: a positive harmonic function with value
`1/2` at the center is the Poisson integral of a probability measure. -/
theorem IsPositiveHarmonic.exists_eq_halfPoisson {u : ℂ → ℝ} (hu : IsPositiveHarmonic u) :
    ∃ μ : Measure S1, IsProbabilityMeasure μ ∧ EqOn u (halfPoisson μ) (ball 0 1) := by
  obtain ⟨F, hF, hFu⟩ := hu.harmonic.exists_analyticOnNhd_ball_re_eq
  obtain ⟨ν, hν, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add
    hF.differentiableOn fun w hw => (hu.pos w hw).le.trans_eq (hFu hw).symm
  have hre : ∀ z ∈ ball (0 : ℂ) 1, u z = (ν.herglotzTransform z).re := fun z hz => by
    rw [← hFu hz]
    change (F z).re = _
    rw [hrep z hz, Complex.add_re, Complex.re_ofReal_mul]
    simp
  have hmass : ν.real univ = 1 / 2 := by
    have h := hre 0 (mem_ball_self one_pos)
    rw [hu.zero, Measure.herglotzTransform_zero, Complex.ofReal_re] at h
    exact h.symm
  let e : S1 ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have he : (AddCircle.toCircle : S1 → Circle) = e :=
    funext fun x => (AddCircle.homeomorphCircle_apply one_ne_zero x).symm
  let μ : Measure S1 := (2 : ENNReal) • ν.map e.symm
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [smul_apply, Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ,
      preimage_univ, ← ofReal_measureReal, hmass, smul_eq_mul,
      show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two]
    norm_num
  refine ⟨μ, hμ, fun z hz => ?_⟩
  have hmap : μ.map e = (2 : ENNReal) • ν := by
    rw [Measure.map_smul _ e.continuous.measurable.aemeasurable,
      Measure.map_map e.continuous.measurable e.symm.continuous.measurable, e.self_comp_symm,
      Measure.map_id]
  rw [halfPoisson_eq hz, hre z hz, he, hmap, Measure.herglotzTransform_def,
    Measure.herglotzTransform_def, integral_smul_measure]
  simp

/-- The Fourier constants of a function are unique. -/
theorem HasFourierConstants.unique {u : ℂ → ℝ} {a b a' b' : ℕ → ℝ}
    (h : HasFourierConstants u a b) (h' : HasFourierConstants u a' b') : a = a' ∧ b = b' := by
  -- along the ray through `ζ` the expansion is a power series in the radius
  have key : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ k,
      (a k - a' k) * (ζ ^ (k + 1)).re + (b k - b' k) * (ζ ^ (k + 1)).im = 0 := by
    intro ζ hζ k
    obtain ⟨c, hc0, hc⟩ : ∃ c : ℕ → ℝ, c 0 = 0 ∧ ∀ k, c (k + 1) =
        (a k - a' k) * (ζ ^ (k + 1)).re + (b k - b' k) * (ζ ^ (k + 1)).im :=
      ⟨fun n => Nat.casesOn n 0 fun k =>
        (a k - a' k) * (ζ ^ (k + 1)).re + (b k - b' k) * (ζ ^ (k + 1)).im, rfl, fun _ => rfl⟩
    rw [← hc]
    obtain ⟨p, hp0⟩ : ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, ∀ n, p.coeff n = c n :=
      ⟨.ofScalars ℝ c, fun n => FormalMultilinearSeries.coeff_ofScalars⟩
    have hp : HasFPowerSeriesAt (0 : ℝ → ℝ) p 0 := by
      rw [hasFPowerSeriesAt_iff]
      filter_upwards [ball_mem_nhds (0 : ℝ) one_pos] with t ht
      have ht' : (t : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, hζ, mul_one, Complex.norm_real]
        exact mem_ball_zero_iff.mp ht
      have h1 := (h _ ht').sub (h' _ ht')
      rw [sub_self] at h1
      have h2 : HasSum (fun n => t ^ (n + 1) • p.coeff (n + 1)) 0 := by
        convert h1 using 2 with n
        have h3 : ((t : ℂ) * ζ) ^ (n + 1) = ((t ^ (n + 1) : ℝ) : ℂ) * ζ ^ (n + 1) := by
          rw [mul_pow, Complex.ofReal_pow]
        rw [h3, Complex.re_ofReal_mul, Complex.im_ofReal_mul, hp0, hc, smul_eq_mul]
        ring
      have h4 := (hasSum_nat_add_iff (f := fun n => t ^ n • p.coeff n) 1).mp h2
      simpa [hp0, hc0] using h4
    rw [← hp0, hp.eq_zero]
    rfl
  constructor <;> funext k
  · have := key 1 norm_one k
    simp at this
    linarith
  · have h1 : ((Complex.exp ((π / (2 * (k + 1)) : ℝ) * Complex.I)) ^ (k + 1)) = Complex.I := by
      rw [← Complex.exp_nat_mul]
      nth_rewrite 2 [← Complex.exp_pi_div_two_mul_I]
      congr 1
      push_cast
      have : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
      field_simp
    have := key _ (Complex.norm_exp_ofReal_mul_I (π / (2 * (k + 1)))) k
    rw [h1] at this
    simp at this
    linarith

/-- **The Fourier constants of positive harmonic functions**, after C. Carathéodory (1911). The
points `(a_1, b_1, …, a_d, b_d)` of the positive harmonic functions
`1/2 + ∑_k r^k (a_k cos kθ + b_k sin kθ)` on the open unit disk form the convex hull of the
trigonometric moment curve. -/
theorem mem_trigMomentBody_iff_exists_harmonic (hd : 1 ≤ d) :
    y ∈ trigMomentBody d ↔ ∃ (u : ℂ → ℝ) (a b : ℕ → ℝ),
      IsPositiveHarmonic u ∧ HasFourierConstants u a b ∧ fourierVector d a b = y := by
  constructor
  · intro hy
    obtain ⟨μ, hμ, rfl⟩ := (mem_trigMomentBody_iff_exists_measure hd).mp hy
    exact ⟨halfPoisson μ, _, _, isPositiveHarmonic_halfPoisson μ,
      hasFourierConstants_halfPoisson μ, (integral_trigMoment μ d).symm⟩
  · rintro ⟨u, a, b, hu, hab, rfl⟩
    obtain ⟨μ, hμ, huμ⟩ := hu.exists_eq_halfPoisson
    have h : HasFourierConstants u _ _ := fun z hz =>
      (huμ hz).symm ▸ hasFourierConstants_halfPoisson μ z hz
    obtain ⟨rfl, rfl⟩ := hab.unique h
    rw [← integral_trigMoment]
    exact integral_trigMoment_mem d

/-- **Uniqueness on the boundary**, after C. Carathéodory (1911). If a point `y` lies on the
boundary of the convex hull of the trigonometric moment curve, then exactly one positive harmonic
function `1/2 + ∑_k r^k (a_k cos kθ + b_k sin kθ)` on the open unit disk has the constants
`(a_1, b_1, …, a_d, b_d) = y`. It is half a convex combination of at most `d` Poisson kernels. -/
theorem exists_eq_sum_poissonKernel_of_frontier (hd : 1 ≤ d)
    (hy : y ∈ frontier (trigMomentBody d)) :
    ∃ w : S1 →₀ ℝ, RepresentsTrigMoments w y ∧ w.support.card ≤ d ∧
      ∃ u : ℂ → ℝ, IsPositiveHarmonic u ∧
        (∃ a b, HasFourierConstants u a b ∧ fourierVector d a b = y) ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          u z = 1 / 2 * ∑ x ∈ w.support, w x * poissonKernel 0 z (AddCircle.toCircle x)) ∧
        ∀ (u' : ℂ → ℝ) (a b : ℕ → ℝ), IsPositiveHarmonic u' → HasFourierConstants u' a b →
          fourierVector d a b = y → EqOn u' u (ball 0 1) := by
  obtain ⟨w, hw, hs⟩ := boundary_support hd hy
  have := hw.isProbabilityMeasure
  refine ⟨w, hw, hs, halfPoisson (atomicMeasure w), isPositiveHarmonic_halfPoisson _,
    ⟨_, _, hasFourierConstants_halfPoisson _, ?_⟩, fun z hz => ?_, fun u' a b hu' hab hy' => ?_⟩
  · rw [← integral_trigMoment, hw.integral]
  · rw [halfPoisson, integral_atomicMeasure hw.nonneg (continuous_poissonKernel_toCircle hz)]
    rfl
  · obtain ⟨μ, hμ, huμ⟩ := hu'.exists_eq_halfPoisson
    have h : HasFourierConstants u' _ _ := fun z hz =>
      (huμ hz).symm ▸ hasFourierConstants_halfPoisson μ z hz
    obtain ⟨rfl, rfl⟩ := hab.unique h
    rw [← integral_trigMoment] at hy'
    rwa [hw.eq_atomicMeasure hs hy'] at huμ

end ZeroMeanRoots
