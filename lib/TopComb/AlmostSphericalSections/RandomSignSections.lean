module

public import TopComb.AlmostSphericalSections.Basic
public import TopComb.MetricEmbeddings.RandomRows
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TopComb.AlmostSphericalSections.KashinDecomposition
import TopComb.AlmostSphericalSections.Nets
import TopComb.MetricEmbeddings.JohnsonLindenstrauss

/-!
# Sections of the crosspolytope from random signs

Let `A` be a matrix with `n` rows and `k` columns whose entries are independent and equal to `1` or
`-1` with probability `1 / 2` each. If `200 k ≤ n`, then with probability at least
`1 - 3 exp (-n / 50)` the image of `ℝᵏ` under `A` is a `k`-dimensional subspace `L` of `ℝⁿ` and the
section of the crosspolytope `|x₁| + ⋯ + |x_n| ≤ 1` by `L` is `13`-almost spherical. The same holds
for all random matrices with normalized independent rows, for example for Gaussian matrices.

Let `u` be a unit vector of `ℝᵏ`. The coordinates `X_i` of `A u` are independent, with `E X_i² = 1`
and `E X_i⁴ ≤ 18 / 5`, so that `E |X_i| ≥ 21 / 40`. Hence the sum of the `|X_i|` is at most `n / 4`
only with an exponentially small probability. The probability that `‖A u‖ > √(2 n)` is also
exponentially small. A net of the unit sphere with at most `27ᵏ` points extends the two inequalities
to all unit vectors.

* `TopComb.MetricEmbeddings.HasNormalizedRows.measureReal_sum_abs_le_le`: the lower tail of the sum
  of the absolute values.
* `TopComb.MetricEmbeddings.HasNormalizedRows.measureReal_not_isAlmostSpherical_range_le`: sections
  from random rows.
* `TopComb.measureReal_not_isAlmostSpherical_range_rademacher_le`: sections from random signs.

## References

* V. D. Milman, G. Schechtman, *Asymptotic Theory of Finite Dimensional Normed Spaces*, Lecture
  Notes in Math. 1200, Springer, 1986.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.4.
-/

public section

open MeasureTheory ProbabilityTheory Metric Module TauCeti.Probability TopComb.MetricEmbeddings

open scoped RealInnerProductSpace

namespace TopComb

section OneVariable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}

/-- The fourth power is bounded by the hyperbolic cosine. -/
private theorem pow_four_le_cosh (x : ℝ) : x ^ 4 ≤ 24 * (Real.cosh x - 1 - x ^ 2 / 2) := by
  have h1 := sum_le_hasSum (Finset.range 3)
    (fun i _ => div_nonneg ((even_two_mul i).pow_nonneg x) (Nat.cast_nonneg _)) (Real.hasSum_cosh x)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
  norm_num [Nat.factorial] at h1
  linarith

private theorem exp_neg_le {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hy
  have h2 : 0 < 1 + y + y ^ 2 / 2 := by positivity
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos y)]
  have h3 : 0 ≤ 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
  nlinarith [mul_le_mul_of_nonneg_left h1 h3, sq_nonneg (y ^ 2)]

/-- **The mean of the absolute value.** A random variable `X` with `E X² = 1` and
`E exp (t X) ≤ exp (t² / 2)` for all `t` satisfies `E |X| ≥ 21 / 40`. -/
theorem le_integral_abs_of_hasSubgaussianMGF (hX : HasSubgaussianMGF X 1 P)
    (h2 : ∫ ω, X ω ^ 2 ∂P = 1) : 21 / 40 ≤ ∫ ω, |X ω| ∂P := by
  have hc : Integrable (fun ω => Real.cosh (X ω)) P := by
    have h3 := ((hX.integrable_exp_mul 1).add (hX.integrable_exp_mul (-1))).div_const 2
    refine h3.congr (.of_forall fun ω => ?_)
    simp [Real.cosh_eq]
  have hc1 : ∫ ω, Real.cosh (X ω) ∂P ≤ Real.exp (1 / 2) := by
    have h3 : ∫ ω, Real.cosh (X ω) ∂P = (mgf X P 1 + mgf X P (-1)) / 2 := by
      rw [mgf, mgf, ← integral_add (hX.integrable_exp_mul 1) (hX.integrable_exp_mul (-1)),
        ← integral_div]
      simp [Real.cosh_eq]
    have h4 := hX.mgf_le 1
    have h5 := hX.mgf_le (-1)
    norm_num at h4 h5
    rw [h3]
    linarith
  have hs : Integrable (fun ω => X ω ^ 2) P := (hX.memLp 2).integrable_sq
  have ha : Integrable (fun ω => |X ω|) P := hX.integrable.abs
  have he : Real.exp (1 / 2) ≤ 1.65 := by
    have h3 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [h3]
    linarith [Real.exp_one_lt_d9]
  have h3 : ∀ ω, X ω ^ 2 ≤ 4 / 3 * |X ω| + 2 * (Real.cosh (X ω) - 1 - X ω ^ 2 / 2) := fun ω => by
    have h4 := pow_four_le_cosh (X ω)
    have h5 : 0 ≤ |X ω| * ((|X ω| - 2) ^ 2 * (|X ω| + 4)) := by positivity
    have h6 : |X ω| ^ 4 = X ω ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    have h7 : |X ω| ^ 2 = X ω ^ 2 := sq_abs _
    nlinarith
  have hc2 : Integrable (fun ω => Real.cosh (X ω) - 1) P := hc.sub (integrable_const 1)
  have hr : Integrable (fun ω => 2 * (Real.cosh (X ω) - 1 - X ω ^ 2 / 2)) P :=
    (hc2.sub (hs.div_const 2)).const_mul 2
  have h4 := integral_mono hs ((ha.const_mul (4 / 3)).add hr) h3
  simp only [Pi.add_apply] at h4
  rw [integral_add (ha.const_mul _) hr, integral_const_mul, integral_const_mul,
    integral_sub hc2 (hs.div_const 2),
    integral_sub hc (integrable_const 1), integral_div, h2, integral_const, probReal_univ,
    smul_eq_mul, mul_one] at h4
  linarith

end OneVariable

variable {ι Ω E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : ι → Ω → E}

/-- **The lower tail for the sum of absolute values.** For normalized independent rows
`b₁, …, b_n` and a unit vector `u` the sum of the `|⟪b_i, u⟫|` is at most `n / 4` with probability
at most `exp (-3 n / 80)`. -/
theorem MetricEmbeddings.HasNormalizedRows.measureReal_sum_abs_le_le
    (hb : HasNormalizedRows P b) {u : E} (hu : ‖u‖ = 1) :
    P.real {ω | ∑ i, |⟪b i ω, u⟫| ≤ Fintype.card ι / 4} ≤
      Real.exp (-(3 * Fintype.card ι / 80)) := by
  let Y : ι → Ω → ℝ := fun i ω => |⟪b i ω, u⟫|
  have hm : ∀ i, AEMeasurable (Y i) P := fun i =>
    continuous_abs.measurable.comp_aemeasurable (hb.hasSubgaussianMGF u hu i).aemeasurable
  have hind : ProbabilityTheory.iIndepFun Y P :=
    (hb.iIndepFun u hu).comp (fun _ x => |x|) fun _ => by fun_prop
  have hmgf : ∀ i, mgf (Y i) P (-(1 / 4)) ≤ Real.exp (-(1 / 10)) := fun i => by
    have hX := hb.hasSubgaussianMGF u hu i
    have h2 := hb.integral_sq u hu i
    have h1 := le_integral_abs_of_hasSubgaussianMGF hX h2
    have ha : Integrable (Y i) P := hX.integrable.abs
    have hs : Integrable (fun ω => ⟪b i ω, u⟫ ^ 2) P := (hX.memLp 2).integrable_sq
    have h3 : ∀ ω, Real.exp (-(1 / 4) * Y i ω) ≤ 1 - 1 / 4 * Y i ω + 1 / 32 * ⟪b i ω, u⟫ ^ 2 :=
      fun ω => by
      have h4 := exp_neg_le (y := 1 / 4 * Y i ω) (mul_nonneg (by norm_num) (abs_nonneg _))
      have h5 : Y i ω ^ 2 = ⟪b i ω, u⟫ ^ 2 := sq_abs _
      rw [neg_mul]
      nlinarith
    have hi : Integrable (fun ω => 1 - 1 / 4 * Y i ω) P :=
      (integrable_const 1).sub (ha.const_mul _)
    have h4 := integral_mono_of_nonneg (.of_forall fun ω => (Real.exp_pos _).le)
      (hi.add (hs.const_mul (1 / 32))) (.of_forall h3)
    simp only [Pi.add_apply] at h4
    rw [integral_add hi (hs.const_mul _), integral_sub (integrable_const 1) (ha.const_mul _),
      integral_const_mul, integral_const_mul, h2, integral_const, probReal_univ, smul_eq_mul,
      mul_one] at h4
    refine h4.trans (le_trans ?_ (Real.add_one_le_exp _))
    linarith
  have hsum : Integrable (fun ω => Real.exp (-(1 / 4) * ∑ i, Y i ω)) P := by
    refine Integrable.of_bound ?_ 1 (.of_forall fun ω => ?_)
    · exact (Real.continuous_exp.measurable.comp_aemeasurable
        ((Finset.aemeasurable_fun_sum _ fun i _ => hm i).const_mul _)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have : 0 ≤ ∑ i, Y i ω := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith
  have h1 := measure_le_le_exp_mul_mgf (μ := P) (X := fun ω => ∑ i, Y i ω)
    (Fintype.card ι / 4) (t := -(1 / 4)) (by norm_num) hsum
  have h2 : mgf (fun ω => ∑ i, Y i ω) P (-(1 / 4)) ≤ Real.exp (-(1 / 10)) ^ Fintype.card ι := by
    have h3 : (fun ω => ∑ i, Y i ω) = ∑ i, Y i := by
      ext ω
      simp
    rw [h3, hind.mgf_sum₀ hm Finset.univ]
    calc ∏ i, mgf (Y i) P (-(1 / 4)) ≤ ∏ _i : ι, Real.exp (-(1 / 10)) := by
          gcongr with i
          · exact fun i _ => mgf_nonneg
          · exact hmgf i
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  refine (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- **Sections of the crosspolytope from random rows.** Let `b₁, …, b_n` be normalized independent
rows in a Euclidean space of dimension `k` with `200 k ≤ n`. With the exception of an event of
probability at most `3 exp (-n / 50)` the range of the map `x ↦ (⟪b₁, x⟫, …, ⟪b_n, x⟫)` has
dimension `k` and its intersection with the crosspolytope is `13`-almost spherical. -/
theorem MetricEmbeddings.HasNormalizedRows.measureReal_not_isAlmostSpherical_range_le
    [FiniteDimensional ℝ E] (hb : HasNormalizedRows P b) (hk : 200 * finrank ℝ E ≤ Fintype.card ι) :
    P.real {ω | ¬(finrank ℝ (LinearMap.range (rowMap (b · ω)).toLinearMap) = finrank ℝ E ∧
      IsAlmostSpherical 13 ((↑) ⁻¹' {x : EuclideanSpace ℝ ι | ∑ i, |x i| ≤ 1} :
        Set (LinearMap.range (rowMap (b · ω)).toLinearMap)))} ≤
      3 * Real.exp (-(Fintype.card ι / 50)) := by
  set n := Fintype.card ι with hn
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · rw [hn0]
    norm_num
    exact measureReal_le_one.trans (by norm_num)
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
  have hk' : 200 * (finrank ℝ E : ℝ) ≤ n := by exact_mod_cast hk
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_finset_net_sphere E (η := 1 / 13) (by norm_num)
  norm_num at hN3
  let B : E → Set Ω := fun u => {ω | ∑ i, |⟪b i ω, u⟫| ≤ n / 4} ∪
    {ω | ¬(√((1 - 1) * Fintype.card ι) ≤ ‖rowMap (b · ω) u‖ ∧
      ‖rowMap (b · ω) u‖ ≤ √((1 + 1) * Fintype.card ι))}
  have hB : ∀ u ∈ N, P.real (B u) ≤ 3 * Real.exp (-(3 * n / 80)) := fun u hu => by
    have h1 := hb.measureReal_sum_abs_le_le (hN1 u hu)
    have h2 := hb.measureReal_not_le zero_le_one le_rfl (hN1 u hu)
    have h3 : Real.exp (-(Fintype.card ι * ((1 : ℝ) ^ 2 / 4 - 3 * 1 ^ 3 / 16))) ≤
        Real.exp (-(3 * n / 80)) := Real.exp_le_exp.2 (by linarith)
    exact (measureReal_union_le _ _).trans (by linarith)
  have hsub : {ω | ¬(finrank ℝ (LinearMap.range (rowMap (b · ω)).toLinearMap) = finrank ℝ E ∧
      IsAlmostSpherical 13 ((↑) ⁻¹' {x : EuclideanSpace ℝ ι | ∑ i, |x i| ≤ 1} :
        Set (LinearMap.range (rowMap (b · ω)).toLinearMap)))} ⊆ ⋃ u ∈ N, B u := by
    intro ω hω
    by_contra hcon
    refine hω ?_
    simp only [B, Set.mem_iUnion, not_exists, Set.mem_union, not_or, Set.mem_ofPred_eq, not_not,
      not_le] at hcon
    set T := rowMap (b · ω)
    -- the two norms on the space `E`
    let p₁ : Seminorm ℝ E := Seminorm.of (fun x => ∑ i, |T x i|)
      (fun x y => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => by
          rw [map_add]
          exact abs_add_le _ _)
      (fun c x => by simp [map_smul, abs_mul, Finset.mul_sum])
    let p₂ : Seminorm ℝ E := (normSeminorm ℝ (EuclideanSpace ℝ ι)).comp T.toLinearMap
    have h2n : √((1 + 1) * (Fintype.card ι : ℝ)) = √2 * √n := by
      rw [one_add_one_eq_two, Real.sqrt_mul zero_le_two]
    have hs2 : √2 ≤ 17 / 12 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hsn : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn1.le
    have hsn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn1
    have hu2 : ∀ y ∈ N, p₂ y ≤ 17 / 12 * √n := fun y hy => by
      have h1 := (hcon y hy).2.2
      rw [h2n] at h1
      exact h1.trans (by gcongr)
    have hu1 : ∀ y ∈ N, p₁ y ≤ 17 / 12 * n := fun y hy => by
      have h1 := sum_abs_le_sqrt_card_mul_norm (T y)
      have h2 : √(n : ℝ) * ‖T y‖ ≤ √n * (17 / 12 * √n) := by
        gcongr
        exact hu2 y hy
      calc p₁ y ≤ √n * ‖T y‖ := h1
        _ ≤ √n * (17 / 12 * √n) := h2
        _ = 17 / 12 * n := by rw [mul_left_comm, hsn]
    have hl1 : ∀ y ∈ N, (n : ℝ) / 4 ≤ p₁ y := fun y hy => (hcon y hy).1.le
    have h1 : ∀ x, n / 8 * ‖x‖ ≤ ∑ i, |T x i| := fun x => by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      have hx0 := norm_pos_iff.2 hx
      have h2 := le_seminorm_of_net p₁ (by norm_num) hN2 hu1 hl1 (norm_smul_inv_norm (𝕜 := ℝ) hx)
      rw [map_smul_eq_mul, RCLike.ofReal_real_eq_id, id, norm_inv, norm_norm, inv_mul_eq_div,
        le_div_iff₀ hx0] at h2
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hx0.le) h2
      norm_num
      linarith
    have h2 : ∀ x, ‖T x‖ ≤ 221 / 144 * √n * ‖x‖ := fun x => by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      have hx0 := norm_pos_iff.2 hx
      have h2 := seminorm_le_of_net p₂ (by norm_num) hN2 hu2 (norm_smul_inv_norm (𝕜 := ℝ) hx)
      rw [map_smul_eq_mul, RCLike.ofReal_real_eq_id, id, norm_inv, norm_norm, inv_mul_eq_div,
        div_le_iff₀ hx0] at h2
      refine le_trans h2 (mul_le_mul_of_nonneg_right ?_ hx0.le)
      norm_num
      linarith
    have hinj : Function.Injective T.toLinearMap := (injective_iff_map_eq_zero _).2 fun x hx => by
      have h3 := h1 x
      rw [show T x = 0 from hx] at h3
      simp only [PiLp.zero_apply, abs_zero, Finset.sum_const_zero] at h3
      refine norm_le_zero_iff.1 ?_
      by_contra! h4
      have : 0 < n / 8 * ‖x‖ := by positivity
      linarith
    refine ⟨LinearMap.finrank_range_of_inj hinj, 0, 1 / √n, by positivity, ?_, ?_⟩
    · rintro ⟨y, _⟩ hy
      rw [mem_closedBall_zero_iff, ← Submodule.norm_coe, le_div_iff₀' hsn0] at hy
      exact (sum_abs_le_sqrt_card_mul_norm y).trans hy
    · rintro ⟨_, x, rfl⟩ hy
      rw [mem_closedBall_zero_iff, ← Submodule.norm_coe, mul_one_div, le_div_iff₀' hsn0]
      have h3 : n / 8 * ‖x‖ ≤ 1 := (h1 x).trans hy
      calc √n * ‖T x‖ ≤ √n * (221 / 144 * √n * ‖x‖) := by gcongr; exact h2 x
        _ = 221 / 18 * (n / 8 * ‖x‖) := by
          rw [show √(n : ℝ) * (221 / 144 * √n * ‖x‖) = 221 / 144 * (√n * √n) * ‖x‖ by ring, hsn]
          ring
        _ ≤ 13 := by linarith
  refine ((measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le N _)).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ hB).trans ?_
  rw [nsmul_eq_mul]
  have h27 : (27 : ℝ) ^ finrank ℝ E ≤ Real.exp (7 * n / 400) := by
    have h1 : (27 : ℝ) ≤ Real.exp (7 / 2) := by
      have h2 : Real.exp (7 / 2) ^ 2 = Real.exp 1 ^ 7 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        norm_num
      refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
      rw [h2]
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 7)
      norm_num
    calc (27 : ℝ) ^ finrank ℝ E ≤ Real.exp (7 / 2) ^ finrank ℝ E := by gcongr
      _ = Real.exp (finrank ℝ E * (7 / 2)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  calc (N.card : ℝ) * (3 * Real.exp (-(3 * n / 80)))
      ≤ Real.exp (7 * n / 400) * (3 * Real.exp (-(3 * n / 80))) := by
        gcongr
        exact hN3.trans h27
    _ = 3 * Real.exp (-(n / 50)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring

/-- **Schechtman's sections of the crosspolytope from random signs** (J. Matoušek, *Lectures on
Discrete Geometry*, Section 14.4). Let `A` be a matrix with `n` rows and `k` columns, `200 k ≤ n`,
with independent entries that are `1` or `-1` with probability `1 / 2` each. With the exception of
an event of probability at most `3 exp (-n / 50)` the image of `ℝᵏ` under `A` has dimension `k` and
its intersection with the crosspolytope of `ℝⁿ` is `13`-almost spherical. -/
theorem measureReal_not_isAlmostSpherical_range_rademacher_le {κ : Type*} [Fintype κ]
    [DecidableEq κ] {X : ι × κ → Ω → ℝ} (hX : ∀ p, Measurable (X p)) (hind : iIndepFun X P)
    (hlaw : ∀ p, HasLaw (X p) rademacherMeasure P)
    (hk : 200 * Fintype.card κ ≤ Fintype.card ι) :
    P.real {ω | ¬(finrank ℝ (LinearMap.range
        (Matrix.toEuclideanLin (Matrix.of fun i j => X (i, j) ω))) = Fintype.card κ ∧
      IsAlmostSpherical 13 ((↑) ⁻¹' {x : EuclideanSpace ℝ ι | ∑ i, |x i| ≤ 1} :
        Set (LinearMap.range (Matrix.toEuclideanLin (Matrix.of fun i j => X (i, j) ω)))))} ≤
      3 * Real.exp (-(Fintype.card ι / 50)) := by
  have h1 := (hasNormalizedRows_of_rademacher hX hind
    hlaw).measureReal_not_isAlmostSpherical_range_le (by rwa [finrank_euclideanSpace])
  have h2 : ∀ ω, Matrix.toEuclideanLin (Matrix.of fun i j => X (i, j) ω) =
      (rowMap fun i => (WithLp.toLp 2 fun j => X (i, j) ω : EuclideanSpace ℝ κ)).toLinearMap :=
    fun ω => by
    ext x i
    simp [Matrix.toEuclideanLin, PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [finrank_euclideanSpace] at h1
  let Q : (EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι) → Prop := fun T =>
    finrank ℝ (LinearMap.range T) = Fintype.card κ ∧
      IsAlmostSpherical 13 ((↑) ⁻¹' {x : EuclideanSpace ℝ ι | ∑ i, |x i| ≤ 1} :
        Set (LinearMap.range T))
  change P.real {ω | ¬Q (Matrix.toEuclideanLin (Matrix.of fun i j => X (i, j) ω))} ≤ _
  simp only [h2]
  exact h1

end TopComb
