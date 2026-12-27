module

public import TopComb.AlmostSphericalSections.Basic
public import TopComb.AlmostSphericalSections.Nets
public import TopComb.MeasureConcentration.Gaussian

/-!
# Gaussian maps and almost ellipsoidal sections

Let `g₁, …, g_k` be independent standard Gaussian vectors in `ℝⁿ`. For a unit vector `x ∈ ℝᵏ` the
vector `x₁ g₁ + ⋯ + x_k g_k` is again a standard Gaussian vector. If `p` is a norm with
`p ≤ b ‖·‖`, then the value of `p` at this vector is close to the mean `M` of `p` with a probability
that depends only on `M / b`. Together with a net on the unit sphere of `ℝᵏ` this gives a linear map
`S : ℝᵏ → ℝⁿ` such that `p (S x)` is almost proportional to `‖x‖`, for all `k` up to a multiple of
`(M / b)²`. The image of `S` is an almost ellipsoidal section of the unit ball of `p`.

* `TopComb.map_sum_smul_stdGaussian`: the law of `x₁ g₁ + ⋯ + x_k g_k`.
* `TopComb.exists_linearMap_seminorm_bounds`: almost isometric maps from a Euclidean space.
* `TopComb.IsSymmetricBody.exists_isAlmostEllipsoidal_section`: sections of symmetric bodies.

## References

* G. Pisier, *Probabilistic methods in the geometry of Banach spaces*, Probability and Analysis,
  Lecture Notes in Math. 1206 (1986), 167–241.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.4.
-/

public section

open MeasureTheory ProbabilityTheory Metric Module

open scoped NNReal RealInnerProductSpace

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ}

/-- **Combinations of Gaussian vectors.** If `x` is a unit vector of `ℝᵏ` and `g₁, …, g_k` are
independent standard Gaussian vectors in `E`, then `x₁ g₁ + ⋯ + x_k g_k` is a standard Gaussian
vector. -/
theorem map_sum_smul_stdGaussian {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ = 1) :
    (Measure.pi fun _ : Fin k => stdGaussian E).map (fun ω => ∑ i, x i • ω i) = stdGaussian E := by
  have hm : Measurable fun ω : Fin k → E => ∑ i, x i • ω i := by fun_prop
  apply Measure.ext_of_charFun (E := E)
  ext t
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have h1 : ∀ ω : Fin k → E, Complex.exp (⟪∑ i, x i • ω i, t⟫ * Complex.I) =
      ∏ i, Complex.exp (⟪ω i, x i • t⟫ * Complex.I) := fun ω => by
    rw [← Complex.exp_sum, sum_inner, Complex.ofReal_sum, Finset.sum_mul]
    simp only [real_inner_smul_left, real_inner_smul_right]
  simp only [h1]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin k => stdGaussian E)
    (f := fun i v => Complex.exp (⟪v, x i • t⟫ * Complex.I))]
  simp only [← charFun_apply, charFun_stdGaussian]
  rw [← Complex.exp_sum]
  congr 1
  have h2 : ∑ i, x i ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
  simp only [norm_smul, Real.norm_eq_abs, Complex.ofReal_mul, mul_pow]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  congr 2
  have h3 : ∑ i, (x i : ℂ) ^ 2 = 1 := by exact_mod_cast h2
  have h4 : ∀ i, ((|x i| : ℝ) : ℂ) ^ 2 = (x i : ℂ) ^ 2 := fun i => by
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  simp only [h4]
  rw [← Finset.sum_mul, h3, one_mul]

/-- **Almost isometric maps from a Euclidean space.** Let `p` be a seminorm on `E` with
`p x ≤ b ‖x‖`, let `M` be its mean with respect to the standard Gaussian measure, and let
`0 < ε ≤ 1`. If `k log (17 / ε) + log 2 < ε² M² / (128 b²)`, then there are an injective linear map
`S` from the Euclidean space `ℝᵏ` to `E` and a number `a > 0` such that
`a ‖x‖ ≤ p (S x) ≤ (1 + ε) a ‖x‖` for all `x`. -/
theorem exists_linearMap_seminorm_bounds (p : Seminorm ℝ E) {b : ℝ} (hb : 0 < b)
    (hp : ∀ x, p x ≤ b * ‖x‖) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hk : k * Real.log (17 / ε) + Real.log 2 <
      ε ^ 2 * (∫ x, p x ∂stdGaussian E) ^ 2 / (128 * b ^ 2)) :
    ∃ S : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E, Function.Injective S ∧ ∃ a : ℝ, 0 < a ∧
      ∀ x, a * ‖x‖ ≤ p (S x) ∧ p (S x) ≤ (1 + ε) * a * ‖x‖ := by
  set M := ∫ x, p x ∂stdGaussian E with hM
  have hlog : 0 ≤ Real.log (17 / ε) := Real.log_nonneg (by
    rw [le_div_iff₀ hε]
    linarith)
  have hM0 : 0 < M := by
    refine lt_of_le_of_ne (integral_nonneg fun x => apply_nonneg p x) fun h => ?_
    rw [← h] at hk
    have h1 : 0 ≤ (k : ℝ) * Real.log (17 / ε) := by positivity
    have h2 := Real.log_pos one_lt_two
    norm_num at hk
    linarith
  have hf : LipschitzWith ⟨b, hb.le⟩ p := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact (abs_sub_map_le_sub p x y).trans (hp _)
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_finset_net_sphere (EuclideanSpace ℝ (Fin k))
    (show 0 < ε / 8 by positivity)
  rw [finrank_euclideanSpace_fin] at hN3
  set P := Measure.pi fun _ : Fin k => stdGaussian E
  set s := ε * M / 8 with hs
  let B : Set E := {v | s ≤ |p v - M|}
  have hB : MeasurableSet B :=
    measurableSet_le measurable_const (hf.continuous.sub continuous_const).abs.measurable
  have hBP : (stdGaussian E).real B ≤ 2 * Real.exp (-(ε ^ 2 * M ^ 2 / (128 * b ^ 2))) := by
    refine (stdGaussian_le_abs_sub_integral hf (show 0 ≤ s by positivity)).trans (le_of_eq ?_)
    change 2 * Real.exp (-s ^ 2 / (2 * b ^ 2)) = _
    congr 2
    rw [hs]
    field_simp
    norm_num
  have hyP : ∀ y ∈ N, P.real {ω | ∑ i, y i • ω i ∈ B} = (stdGaussian E).real B := fun y hy => by
    rw [← map_sum_smul_stdGaussian (hN1 y hy), map_measureReal_apply (by fun_prop) hB]
    rfl
  obtain ⟨ω, hω⟩ : ∃ ω : Fin k → E, ∀ y ∈ N, ∑ i, y i • ω i ∉ B := by
    by_contra! hall
    have h1 : (Set.univ : Set (Fin k → E)) ⊆ ⋃ y ∈ N, {ω | ∑ i, y i • ω i ∈ B} := fun ω _ => by
      obtain ⟨y, hy, h⟩ := hall ω
      exact Set.mem_biUnion hy h
    have h2 := (measureReal_mono (μ := P) h1 (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le N _)
    rw [probReal_univ, Finset.sum_congr rfl hyP, Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (N.card : ℝ) ≤ Real.exp (k * Real.log (17 / ε)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      refine hN3.trans (pow_le_pow_left₀ (by positivity) ?_ k)
      rw [show 2 / (ε / 8) = 16 / ε by field_simp; norm_num,
        show 17 / ε = 1 / ε + 16 / ε by ring]
      linarith [(one_le_div hε).2 hε1]
    have h4 : (N.card : ℝ) * (stdGaussian E).real B ≤
        Real.exp (k * Real.log (17 / ε)) *
          (2 * Real.exp (-(ε ^ 2 * M ^ 2 / (128 * b ^ 2)))) :=
      mul_le_mul h3 hBP measureReal_nonneg (Real.exp_pos _).le
    have h5 : Real.exp (k * Real.log (17 / ε)) *
        (Real.exp (Real.log 2) * Real.exp (-(ε ^ 2 * M ^ 2 / (128 * b ^ 2)))) < 1 := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_lt_one_iff]
      linarith
    rw [Real.exp_log two_pos] at h5
    linarith
  let S : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E :=
    { toFun := fun x => ∑ i, x i • ω i
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [mul_smul, Finset.smul_sum] }
  have hS1 : ∀ y ∈ N, |p.comp S y - M| < s := fun y hy => not_le.1 (hω y hy)
  have hu : ∀ y ∈ N, p.comp S y ≤ (1 + ε / 8) * M := fun y hy => by
    linarith [(abs_lt.1 (hS1 y hy)).2]
  have hl : ∀ y ∈ N, (1 - ε / 8) * M ≤ p.comp S y := fun y hy => by
    linarith [(abs_lt.1 (hS1 y hy)).1]
  have hε8 : 0 < 1 - ε / 8 := by linarith
  set a := (1 - 3 * (ε / 8)) * M / (1 - ε / 8) with ha
  have ha0 : 0 < a := div_pos (mul_pos (by linarith) hM0) hε8
  have h1 : ∀ x, ‖x‖ = 1 → a ≤ p (S x) ∧ p (S x) ≤ (1 + ε) * a := fun x hx => by
    refine ⟨le_trans (le_of_eq ?_) (le_seminorm_of_net (p.comp S) (by linarith) hN2 hu hl hx),
      (seminorm_le_of_net (p.comp S) (by linarith) hN2 hu hx).trans ?_⟩
    · rw [ha]
      field_simp
      ring
    · rw [ha, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hε8.le
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hM0.le
      nlinarith
  have h2 : ∀ x, a * ‖x‖ ≤ p (S x) ∧ p (S x) ≤ (1 + ε) * a * ‖x‖ := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h3 := h1 (‖x‖⁻¹ • x) (norm_smul_inv_norm (𝕜 := ℝ) hx)
    rwa [map_smul, map_smul_eq_mul, Real.norm_of_nonneg (inv_pos.2 hx').le, inv_mul_eq_div,
      le_div_iff₀ hx', div_le_iff₀ hx'] at h3
  refine ⟨S, (injective_iff_map_eq_zero S).2 fun x hx => ?_, a, ha0, h2⟩
  have h3 := (h2 x).1
  rw [hx, map_zero] at h3
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h3 ha0)

/-- **Almost ellipsoidal sections from the Gaussian mean** (J. Matoušek, *Lectures on Discrete
Geometry*, Section 14.4). Let `K` be a symmetric convex body in `E` whose norm is at most `b ‖·‖`,
let `M` be the mean of this norm with respect to the standard Gaussian measure, and let
`0 < ε ≤ 1`. If `k log (17 / ε) + log 2 < ε² M² / (128 b²)`, then `K` has a `(1 + ε)`-almost
ellipsoidal section of dimension `k`. -/
theorem IsSymmetricBody.exists_isAlmostEllipsoidal_section {K : Set E} (hK : IsSymmetricBody K)
    {b : ℝ} (hb : 0 < b) (hp : ∀ x, gauge K x ≤ b * ‖x‖) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hk : k * Real.log (17 / ε) + Real.log 2 <
      ε ^ 2 * (∫ x, gauge K x ∂stdGaussian E) ^ 2 / (128 * b ^ 2)) :
    ∃ L : Submodule ℝ E, finrank ℝ L = k ∧ IsAlmostEllipsoidal (1 + ε) ((↑) ⁻¹' K : Set L) := by
  obtain ⟨S, hS, a, ha, h⟩ := exists_linearMap_seminorm_bounds hK.seminorm hb hp hε hε1 hk
  refine ⟨S.range, ?_, hK.isAlmostEllipsoidal_section_range (by linarith) hS ha h⟩
  rw [LinearMap.finrank_range_of_inj hS, finrank_euclideanSpace_fin]

end TopComb
