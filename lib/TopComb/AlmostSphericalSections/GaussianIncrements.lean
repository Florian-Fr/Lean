module

public import TopComb.AlmostSphericalSections.Nets
public import TopComb.MeasureConcentration.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TopComb.AlmostSphericalSections.GaussianMaps

/-!
# Lipschitz functions of Gaussian linear maps

Let `g₁, …, g_k` be independent standard Gaussian vectors in a Euclidean space `E` and let `G` be
the random linear map `G x = x₁ g₁ + ⋯ + x_k g_k` from `ℝᵏ` to `E`. Let `f` be a function on `E`
with the Lipschitz constant `b`, and let `M` be its mean with respect to the standard Gaussian
measure. With probability at least `3 / 4` the inequality `|f (G x) - M| ≤ 11 b √k` holds for all
unit vectors `x` at the same time.

The proof uses a remark of G. Schechtman: for unit vectors `x` and `y` the vectors `G (x + y)` and
`G (x - y)` are independent. For a fixed value of the first one, `f (G x) - f (G y)` is an odd
Lipschitz function of the second one. Hence it has mean `0` and the tails of a Gaussian variable of
standard deviation `b ‖x - y‖`. The bound for all `x` follows with a chain of nets of the sphere
with the distances `2⁻ʲ`. No factor `log (1 / ε)` occurs, in contrast to the use of a single net.

* `TopComb.indepFun_sum_smul_stdGaussian`: combinations with orthogonal coefficients are
  independent.
* `TopComb.measureReal_le_abs_sub_le`: the tails of `f (G x) - f (G y)`.
* `TopComb.measureReal_exists_lt_abs_sub_integral_le`: the bound for all unit vectors.

## References

* Y. Gordon, *Gaussian processes and almost spherical sections of convex bodies*, Ann. Probab. 16
  (1988), 180–188.
* G. Schechtman, *A remark concerning the dependence on ε in Dvoretzky's theorem*, Geometric Aspects
  of Functional Analysis (1987–88), Lecture Notes in Math. 1376 (1989), 274–277.
-/

public section

open MeasureTheory ProbabilityTheory Metric Module

open scoped NNReal RealInnerProductSpace

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ}

/-- The characteristic function of a family of independent standard Gaussian vectors. -/
private theorem integral_exp_sum_inner (c : Fin k → E) :
    ∫ ω, Complex.exp ((∑ i, ⟪ω i, c i⟫ : ℝ) * Complex.I)
        ∂(Measure.pi fun _ : Fin k => stdGaussian E) =
      Complex.exp (-(∑ i, ‖c i‖ ^ 2 : ℝ) / 2) := by
  have h1 : ∀ ω : Fin k → E, Complex.exp ((∑ i, ⟪ω i, c i⟫ : ℝ) * Complex.I) =
      ∏ i, Complex.exp (⟪ω i, c i⟫ * Complex.I) := fun ω => by
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
  simp only [h1]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin k => stdGaussian E)
    (f := fun i v => Complex.exp (⟪v, c i⟫ * Complex.I))]
  simp only [← charFun_apply, charFun_stdGaussian]
  rw [← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  push_cast
  rfl

/-- The characteristic function of a combination of independent standard Gaussian vectors. -/
private theorem charFun_sum_smul (a : EuclideanSpace ℝ (Fin k)) (t : E) :
    charFun ((Measure.pi fun _ : Fin k => stdGaussian E).map fun ω => ∑ i, a i • ω i) t =
      Complex.exp (-(‖a‖ ^ 2 * ‖t‖ ^ 2 : ℝ) / 2) := by
  have hm : Measurable fun ω : Fin k → E => ∑ i, a i • ω i := by fun_prop
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have h1 : ∀ ω : Fin k → E, ⟪∑ i, a i • ω i, t⟫ = ∑ i, ⟪ω i, a i • t⟫ := fun ω => by
    rw [sum_inner]
    simp only [real_inner_smul_left, real_inner_smul_right]
  simp only [h1]
  rw [integral_exp_sum_inner]
  congr 4
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq]

/-- **Scaled Gaussian vectors.** The combination of independent standard Gaussian vectors with the
coefficient vector `a` has the law of `‖a‖` times a standard Gaussian vector. -/
theorem map_sum_smul_stdGaussian_eq_map_smul (a : EuclideanSpace ℝ (Fin k)) :
    (Measure.pi fun _ : Fin k => stdGaussian E).map (fun ω => ∑ i, a i • ω i) =
      (stdGaussian E).map fun v => ‖a‖ • v := by
  have hm : Measurable fun ω : Fin k → E => ∑ i, a i • ω i := by fun_prop
  apply Measure.ext_of_charFun (E := E)
  ext t
  rw [charFun_sum_smul, charFun_map_smul, charFun_stdGaussian, norm_smul, norm_norm]
  push_cast
  rw [mul_pow]

/-- **Independence.** Two combinations of independent standard Gaussian vectors with orthogonal
coefficient vectors are independent. -/
theorem indepFun_sum_smul_stdGaussian {a b : EuclideanSpace ℝ (Fin k)} (hab : ⟪a, b⟫ = 0) :
    IndepFun (fun ω : Fin k → E => ∑ i, a i • ω i) (fun ω => ∑ i, b i • ω i)
      (Measure.pi fun _ : Fin k => stdGaussian E) := by
  have ha : Measurable fun ω : Fin k → E => ∑ i, a i • ω i := by fun_prop
  have hb : Measurable fun ω : Fin k → E => ∑ i, b i • ω i := by fun_prop
  rw [indepFun_iff_charFun_prod ha.aemeasurable hb.aemeasurable]
  intro t
  rw [charFun_sum_smul, charFun_sum_smul, charFun_apply,
    integral_map (by fun_prop) (by fun_prop)]
  have h1 : ∀ ω : Fin k → E,
      ⟪WithLp.toLp 2 (∑ i, a i • ω i, ∑ i, b i • ω i), t⟫ =
        ∑ i, ⟪ω i, a i • t.ofLp.1 + b i • t.ofLp.2⟫ := fun ω => by
    rw [WithLp.prod_inner_apply, sum_inner, sum_inner, ← Finset.sum_add_distrib]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_right]
  simp only [h1]
  rw [integral_exp_sum_inner, ← Complex.exp_add]
  congr 1
  have h2 : ∑ i, ‖a i • t.ofLp.1 + b i • t.ofLp.2‖ ^ 2 =
      ‖a‖ ^ 2 * ‖t.ofLp.1‖ ^ 2 + ‖b‖ ^ 2 * ‖t.ofLp.2‖ ^ 2 := by
    have h3 : ∑ i, a i * b i = 0 := by
      rw [← hab, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    have h4 : ∀ i, ‖a i • t.ofLp.1 + b i • t.ofLp.2‖ ^ 2 =
        a i ^ 2 * ‖t.ofLp.1‖ ^ 2 + b i ^ 2 * ‖t.ofLp.2‖ ^ 2 +
          a i * b i * (2 * ⟪t.ofLp.1, t.ofLp.2⟫) := fun i => by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    simp only [h4]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.sum_mul, h3, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    ring
  rw [h2]
  push_cast
  ring

/-- **The tails of the increments.** Let `f` be a function on `E` with the Lipschitz constant `b`,
and let `x`, `y` be unit vectors of `ℝᵏ` with `‖x - y‖ ≤ d`. For independent standard Gaussian
vectors `g₁, …, g_k` the difference of the values of `f` at `∑ xᵢ gᵢ` and `∑ yᵢ gᵢ` is at least `s`
in absolute value with probability at most `2 exp (-s² / (2 b² d²))`. -/
theorem measureReal_le_abs_sub_le {f : E → ℝ} {b : ℝ≥0} (hf : LipschitzWith b f)
    {x y : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {d : ℝ≥0} (hd : ‖x - y‖ ≤ d)
    {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi fun _ : Fin k => stdGaussian E).real
      {ω | s ≤ |f (∑ i, x i • ω i) - f (∑ i, y i • ω i)|} ≤
        2 * Real.exp (-s ^ 2 / (2 * (b * d) ^ 2)) := by
  set P := Measure.pi fun _ : Fin k => stdGaussian E with hP
  set A := (2⁻¹ : ℝ) • (x + y) with hA
  set B := (2⁻¹ : ℝ) • (x - y) with hB
  have hAB : ⟪A, B⟫ = 0 := by
    rw [hA, hB, real_inner_smul_left, real_inner_smul_right, real_inner_add_sub_eq_zero_iff x y |>.2
      (hx.trans hy.symm)]
    simp
  have hAm : Measurable fun ω : Fin k → E => ∑ i, A i • ω i := by fun_prop
  have hBm : Measurable fun ω : Fin k → E => ∑ i, B i • ω i := by fun_prop
  have hxAB : ∀ ω : Fin k → E, ∑ i, x i • ω i = ∑ i, A i • ω i + ∑ i, B i • ω i := fun ω => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]
    congr 1
    simp only [hA, hB, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hyAB : ∀ ω : Fin k → E, ∑ i, y i • ω i = ∑ i, A i • ω i - ∑ i, B i • ω i := fun ω => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]
    congr 1
    simp only [hA, hB, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  let S : Set (E × E) := {q | s ≤ |f (q.1 + q.2) - f (q.1 - q.2)|}
  have hS : MeasurableSet S := by
    have := hf.continuous
    exact measurableSet_le measurable_const (by fun_prop)
  have h1 : P {ω | s ≤ |f (∑ i, x i • ω i) - f (∑ i, y i • ω i)|} =
      ((P.map fun ω => ∑ i, A i • ω i).prod (P.map fun ω => ∑ i, B i • ω i)) S := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hAm.aemeasurable hBm.aemeasurable).1
      (indepFun_sum_smul_stdGaussian hAB), Measure.map_apply (by fun_prop) hS]
    refine congrArg P (Set.ext fun ω => ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, hxAB, hyAB]
  have hAP : IsProbabilityMeasure (P.map fun ω => ∑ i, A i • ω i) :=
    (Measure.isProbabilityMeasure_map_iff hAm.aemeasurable).2 inferInstance
  -- the bound for a fixed value of the first vector
  have h2 : ∀ u : E, (P.map fun ω => ∑ i, B i • ω i) (Prod.mk u ⁻¹' S) ≤
      ENNReal.ofReal (2 * Real.exp (-s ^ 2 / (2 * (b * d) ^ 2))) := fun u => by
    rw [map_sum_smul_stdGaussian_eq_map_smul, Measure.map_apply (by fun_prop)
      (measurable_prodMk_left hS)]
    let h : E → ℝ := fun v => f (u + ‖B‖ • v) - f (u - ‖B‖ • v)
    have hBd : ‖B‖ ≤ d / 2 := by
      rw [hB, norm_smul, norm_inv, Real.norm_of_nonneg two_pos.le]
      linarith
    have hh : LipschitzWith (b * d) h := by
      refine LipschitzWith.of_dist_le_mul fun v w => ?_
      have h3 := hf.dist_le_mul (u + ‖B‖ • v) (u + ‖B‖ • w)
      have h4 := hf.dist_le_mul (u - ‖B‖ • v) (u - ‖B‖ • w)
      rw [dist_add_left, dist_smul₀, norm_norm] at h3
      rw [dist_sub_left, dist_smul₀, norm_norm] at h4
      have h5 : ‖B‖ * dist v w ≤ d / 2 * dist v w := mul_le_mul_of_nonneg_right hBd dist_nonneg
      have h6 := mul_le_mul_of_nonneg_left h5 b.2
      push_cast
      calc dist (h v) (h w) ≤ dist (f (u + ‖B‖ • v)) (f (u + ‖B‖ • w)) +
            dist (f (u - ‖B‖ • v)) (f (u - ‖B‖ • w)) := dist_sub_sub_le _ _ _ _
        _ ≤ _ := by
          simp only [NNReal.val_eq_coe] at h6
          linarith
    have h0 : ∫ v, h v ∂stdGaussian E = 0 := by
      have h8 := IsGaussian.integral_comp_sub_eq_zero_of_odd (stdGaussian E) (f := h) fun v => by
        simp only [h, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, neg_sub]
      simpa using h8
    have h7 := stdGaussian_le_abs_sub_integral hh hs
    rw [h0] at h7
    simp only [sub_zero] at h7
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
    push_cast at h7
    exact h7
  rw [measureReal_def, h1, Measure.prod_apply hS]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The sum of the deviations along the chain of nets. -/
private theorem chain_bound {u : ℕ → ℝ} (h0 : u 0 ≤ 2 * √2)
    (h : ∀ j : ℕ, u (j + 1) ≤ u j + (2⁻¹) ^ j * (2 * √(j + 3))) (j : ℕ) : u j ≤ 11 := by
  have h2 : 2 * √2 ≤ 3 := by
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have h3 : ∀ j : ℕ, u j ≤ 3 + (8 - (j + 8) * (2⁻¹) ^ j) := fun j => by
    induction j with
    | zero => simpa using h0.trans h2
    | succ j ih =>
      have h4 : √((j : ℝ) + 3) ≤ (j + 7) / 4 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [sq_nonneg ((j : ℝ) - 1)]
      have h5 : (0 : ℝ) < (2⁻¹) ^ j := by positivity
      have h6 := mul_le_mul_of_nonneg_left h4 h5.le
      have h7 := h j
      rw [pow_succ]
      push_cast
      nlinarith
  have h4 : (0 : ℝ) ≤ (j + 8) * (2⁻¹) ^ j := by positivity
  linarith [h3 j]

/-- The probabilities of the exceptional events are summable. -/
private theorem tsum_geometric_bound : ∑' j : ℕ, 2 * ((2 : ℝ) / 7) ^ (j + 2) ≤ 1 / 4 := by
  have h1 : ∀ j : ℕ, 2 * ((2 : ℝ) / 7) ^ (j + 2) = 2 * (2 / 7) ^ 2 * (2 / 7) ^ j := fun j => by ring
  rw [tsum_congr h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- **Uniform deviation.** Let `f` be a function on `E` with the Lipschitz constant `b`, let `M` be
its mean with respect to the standard Gaussian measure, and let `g₁, …, g_k` be independent standard
Gaussian vectors in `E`. With the exception of an event of probability at most `1 / 4` the value of
`f` at `∑ xᵢ gᵢ` differs from `M` by at most `11 b √k` for all unit vectors `x ∈ ℝᵏ`. -/
theorem measureReal_exists_lt_abs_sub_integral_le {f : E → ℝ} {b : ℝ≥0} (hb : 0 < b)
    (hf : LipschitzWith b f) :
    (Measure.pi fun _ : Fin k => stdGaussian E).real
      {ω | ∃ x : EuclideanSpace ℝ (Fin k), ‖x‖ = 1 ∧
        11 * b * √k < |f (∑ i, x i • ω i) - ∫ v, f v ∂stdGaussian E|} ≤ 1 / 4 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : ∀ x : EuclideanSpace ℝ (Fin 0), ‖x‖ ≠ 1 := fun x => by
      rw [Subsingleton.elim x 0, norm_zero]
      exact zero_ne_one
    simp [h1]
  set P := Measure.pi fun _ : Fin k => stdGaussian E with hP
  set M := ∫ v, f v ∂stdGaussian E with hM
  have hb' : (0 : ℝ) < b := hb
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  choose N hN1 hN2 hN3 using fun j : ℕ => exists_finset_net_sphere (EuclideanSpace ℝ (Fin k))
    (show (0 : ℝ) < (2⁻¹) ^ j by positivity)
  have hcard : ∀ j, ((N j).card : ℝ) ≤ (2 ^ (j + 2)) ^ k := fun j => by
    have h1 := hN3 j
    rw [finrank_euclideanSpace_fin] at h1
    refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ k)
    have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    rw [inv_pow, div_inv_eq_mul, pow_add]
    linarith
  choose! π hπ1 hπ2 using fun j : ℕ => hN2 j
  -- the exceptional events
  let s : ℕ → ℝ := fun j => b * (2⁻¹) ^ j * (2 * √(k * (j + 3)))
  let B : ℕ → Set (Fin k → E) := fun j => Nat.casesOn j
    (⋃ y ∈ N 0, {ω | b * (2 * √(k * 2)) ≤ |f (∑ i, y i • ω i) - M|})
    fun j => ⋃ y ∈ N (j + 1), {ω | s j ≤ |f (∑ i, y i • ω i) - f (∑ i, π j y i • ω i)|}
  have hprob : ∀ j : ℕ, ((N j).card : ℝ) * (2 * Real.exp (-(2 * (k * (j + 2))))) ≤
      2 * (2 / 7) ^ (j + 2) := fun j => by
    have h1 : Real.exp (-2) ≤ 1 / 7 := by
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      rw [h2]
      nlinarith [Real.exp_one_gt_d9]
    have h2 : Real.exp (-(2 * (k * (j + 2)))) = (Real.exp (-2) ^ (j + 2)) ^ k := by
      rw [← pow_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc ((N j).card : ℝ) * (2 * Real.exp (-(2 * (k * (j + 2)))))
        ≤ (2 ^ (j + 2)) ^ k * (2 * ((1 / 7) ^ (j + 2)) ^ k) := by
          rw [h2]
          have h3 := hcard j
          gcongr
      _ = 2 * ((2 / 7) ^ (j + 2)) ^ k := by
          rw [mul_left_comm, ← mul_pow, ← mul_pow]
          norm_num
      _ ≤ 2 * (2 / 7) ^ (j + 2) := by
          refine mul_le_mul_of_nonneg_left ?_ two_pos.le
          exact pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hk.ne'
  have hB : ∀ j, P.real (B j) ≤ 2 * (2 / 7) ^ (j + 2) := fun j => by
    refine le_trans ?_ (hprob j)
    cases j with
    | zero =>
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (2 * Real.exp (-(2 * (k * (((0 : ℕ) : ℝ) + 2)))))
        fun y hy => ?_).trans_eq (nsmul_eq_mul _ _)
      have h1 := stdGaussian_le_abs_sub_integral hf (show 0 ≤ b * (2 * √(k * 2)) by positivity)
      have hC : MeasurableSet {v | b * (2 * √(k * 2)) ≤ |f v - M|} :=
        measurableSet_le measurable_const (hf.continuous.sub continuous_const).abs.measurable
      have h2 : P.real {ω | b * (2 * √(k * 2)) ≤ |f (∑ i, y i • ω i) - M|} =
          (stdGaussian E).real {v | b * (2 * √(k * 2)) ≤ |f v - M|} := by
        rw [← map_sum_smul_stdGaussian (hN1 0 y hy), map_measureReal_apply (by fun_prop) hC]
        rfl
      refine (h2.trans_le h1).trans (le_of_eq ?_)
      congr 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
      norm_num
    | succ j =>
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (2 * Real.exp (-(2 * (k * (((j + 1 : ℕ) : ℝ) + 2)))))
        fun y hy => ?_).trans_eq (nsmul_eq_mul _ _)
      have hy1 := hN1 (j + 1) y hy
      have h1 := measureReal_le_abs_sub_le hf (d := (2⁻¹) ^ j) hy1 (hN1 j _ (hπ1 j y hy1))
        (by simpa using hπ2 j y hy1) (show 0 ≤ s j by positivity)
      refine h1.trans (le_of_eq ?_)
      congr 2
      simp only [s]
      push_cast
      rw [mul_pow, mul_pow 2, Real.sq_sqrt (by positivity)]
      field_simp
      ring
  have hU : P.real (⋃ j, B j) ≤ 1 / 4 := by
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
    refine (measure_iUnion_le B).trans ?_
    have h1 : Summable fun j : ℕ => 2 * ((2 : ℝ) / 7) ^ (j + 2) :=
      ((summable_nat_add_iff 2).2 (summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (2 : ℝ) / 7 < 1))).mul_left 2
    refine (tsum_le_tsum fun j => ?_).trans ((ENNReal.ofReal_tsum_of_nonneg
      (fun j => by positivity) h1).symm.le.trans (ENNReal.ofReal_le_ofReal tsum_geometric_bound))
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hB j)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hU
  rintro ω ⟨x, hx, hxω⟩
  by_contra hω
  simp only [Set.mem_iUnion, not_exists] at hω
  -- the bound on the nets
  have hnet : ∀ j, ∀ y ∈ N j, |f (∑ i, y i • ω i) - M| ≤ 11 * (b * √k) := by
    have h0 : ∀ y ∈ N 0, |f (∑ i, y i • ω i) - M| < b * (2 * √(k * 2)) := fun y hy =>
      not_le.1 fun h => hω 0 (Set.mem_biUnion hy h)
    have h1 : ∀ j, ∀ y ∈ N (j + 1), |f (∑ i, y i • ω i) - f (∑ i, π j y i • ω i)| < s j :=
      fun j y hy => not_le.1 fun h => hω (j + 1) (Set.mem_biUnion hy h)
    let v : ℕ → ℝ := fun j => Nat.rec (2 * √2) (fun j r => r + (2⁻¹) ^ j * (2 * √(j + 3))) j
    have hv : ∀ j, v j ≤ 11 := chain_bound le_rfl fun j => le_rfl
    have h2 : ∀ j, ∀ y ∈ N j, |f (∑ i, y i • ω i) - M| ≤ v j * (b * √k) := fun j => by
      induction j with
      | zero =>
        intro y hy
        refine (h0 y hy).le.trans (le_of_eq ?_)
        change _ = 2 * √2 * (b * √k)
        rw [Real.sqrt_mul hk0.le]
        ring
      | succ j ih =>
        intro y hy
        have hy1 := hN1 (j + 1) y hy
        have h3 := ih _ (hπ1 j y hy1)
        have h4 := (h1 j y hy).le
        have h5 := abs_sub_le (f (∑ i, y i • ω i)) (f (∑ i, π j y i • ω i)) M
        have h6 : s j = (2⁻¹) ^ j * (2 * √(j + 3)) * (b * √k) := by
          simp only [s]
          rw [Real.sqrt_mul hk0.le]
          ring
        have h7 : v (j + 1) = v j + (2⁻¹) ^ j * (2 * √(j + 3)) := rfl
        rw [h7, add_mul, ← h6]
        linarith
    exact fun j y hy => (h2 j y hy).trans
      (mul_le_mul_of_nonneg_right (hv j) (by positivity))
  -- the limit
  have hlim : Filter.Tendsto (fun j => π j x) Filter.atTop (nhds x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num))
    rw [norm_sub_rev]
    exact hπ2 j x hx
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin k) => |f (∑ i, y i • ω i) - M| := by
    have := hf.continuous
    fun_prop
  have h := le_of_tendsto' ((hcont.tendsto x).comp hlim) fun j => hnet j _ (hπ1 j x hx)
  linarith

end TopComb
