module

public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Integrals of monomials over the unit sphere of a hermitian space

Let `W` be a hermitian space of dimension `d ≥ 1` with an orthonormal basis `b`. For exponents
`α, β : ι → ℕ` the integral of `∏ᵢ conj ⟨bᵢ, s⟩ ^ αᵢ ⟨bᵢ, s⟩ ^ βᵢ` over the unit sphere vanishes for
`α ≠ β`, and it is a multiple of `∏ᵢ αᵢ! / (|α| + d - 1)!` for `α = β`, with a factor which does not
depend on `α` (`TopComb.SphereIntegrals.integral_sphere_monomials`).

The proof compares the integral of the monomials with the weight `exp (-|z|²)` over `W` in cartesian
and in polar coordinates.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped Real ComplexConjugate

namespace TopComb.SphereIntegrals

/-! ### Gaussian integrals over the complex plane -/

/-- The Gaussian integral of `conj z ^ a * z ^ b` over the complex plane. -/
def gauss (a b : ℕ) : ℂ := ∫ z : ℂ, conj z ^ a * z ^ b * (Real.exp (-‖z‖ ^ 2) : ℝ)

theorem gauss_of_ne {a b : ℕ} (h : a ≠ b) : gauss a b = 0 := by
  -- a rotation which multiplies the integrand by a factor different from one
  obtain ⟨u, hu⟩ : ∃ u : Circle, conj (u : ℂ) ^ a * (u : ℂ) ^ b ≠ 1 := by
    refine ⟨Circle.exp 1, fun h1 ↦ ?_⟩
    have h2 : Complex.exp (((b : ℤ) - a : ℤ) * Complex.I) = 1 := by
      rw [← h1, Circle.coe_exp, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
    have h3 : (((b : ℤ) - a : ℤ) : ℝ) = n * (2 * π) := by
      have h4 : ((((b : ℤ) - a : ℤ) : ℝ) : ℂ) = ((n * (2 * π) : ℝ) : ℂ) := by
        refine mul_right_cancel₀ Complex.I_ne_zero ?_
        push_cast at hn ⊢
        linear_combination hn
      exact_mod_cast h4
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [Int.cast_zero, zero_mul] at h3
      have : (b : ℤ) - a = 0 := by exact_mod_cast h3
      omega
    · refine irrational_pi.ne_rat (((b : ℤ) - a : ℤ) / (2 * n)) ?_
      have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn0
      push_cast at h3 ⊢
      field_simp
      linarith
  have h1 := (LinearIsometryEquiv.measurePreserving (rotation u)).integral_comp
    (rotation u).toHomeomorph.measurableEmbedding
    fun z : ℂ ↦ conj z ^ a * z ^ b * (Real.exp (-‖z‖ ^ 2) : ℝ)
  have h2 (z : ℂ) : conj (rotation u z) ^ a * rotation u z ^ b *
      (Real.exp (-‖rotation u z‖ ^ 2) : ℝ) = conj (u : ℂ) ^ a * (u : ℂ) ^ b *
        (conj z ^ a * z ^ b * (Real.exp (-‖z‖ ^ 2) : ℝ)) := by
    rw [LinearIsometryEquiv.norm_map, rotation_apply, map_mul]
    ring
  simp only [h2] at h1
  rw [integral_const_mul] at h1
  have h3 : (conj (u : ℂ) ^ a * (u : ℂ) ^ b - 1) * gauss a b = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero]
    exact h1
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hu)

theorem gauss_self (a : ℕ) : gauss a a = π * a.factorial := by
  have h1 (z : ℂ) : conj z ^ a * z ^ a * (Real.exp (-‖z‖ ^ 2) : ℝ) =
      ((‖z‖ ^ ((2 * a : ℕ) : ℝ) * Real.exp (-‖z‖ ^ (2 : ℝ)) : ℝ) : ℂ) := by
    rw [← mul_pow, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Real.rpow_natCast,
      Real.rpow_two, pow_mul]
    push_cast
    ring
  have h2 := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := ((2 * a : ℕ) : ℝ)) (by norm_num)
    (by have : (0 : ℝ) ≤ ((2 * a : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith)
  have h3 : (((2 * a : ℕ) : ℝ) + 2) / 2 = a + 1 := by push_cast; ring
  rw [gauss]
  simp only [h1]
  rw [integral_complex_ofReal, h2, h3, Real.Gamma_nat_eq_factorial]
  push_cast
  ring

theorem prod_gauss {ι : Type*} [Fintype ι] (α β : ι → ℕ) [Decidable (α = β)] :
    ∫ z : ι → ℂ, ∏ i, (conj (z i) ^ α i * z i ^ β i * (Real.exp (-‖z i‖ ^ 2) : ℝ)) =
      if α = β then (π : ℂ) ^ Fintype.card ι * ∏ i, ((α i).factorial : ℂ) else 0 := by
  rw [integral_fintype_prod_volume_eq_prod fun i (z : ℂ) ↦
    conj z ^ α i * z ^ β i * (Real.exp (-‖z‖ ^ 2) : ℝ)]
  change ∏ i, gauss (α i) (β i) = _
  split_ifs with h
  · subst h
    simp only [gauss_self, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (gauss_of_ne hi)

/-! ### Polar coordinates -/

section Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [Nontrivial E]
  (μ : Measure E) [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- The integral `∫ r ^ k exp (-r²) r ^ (d - 1) dr` over the half line. -/
def radial (d k : ℕ) : ℝ := ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * (r ^ k * Real.exp (-r ^ 2))

/-- The integral of a homogeneous function with the weight `exp (-|x|²)` in polar coordinates. -/
theorem integral_homogeneous (f : E → ℂ) (k : ℕ)
    (hf : ∀ (r : ℝ) x, 0 < r → f (r • x) = (r : ℂ) ^ k * f x) :
    ∫ x, f x * (Real.exp (-‖x‖ ^ 2) : ℝ) ∂μ =
      (∫ s : sphere (0 : E) 1, f s ∂μ.toSphere) * radial (Module.finrank ℝ E) k := by
  let d := Module.finrank ℝ E
  let F (x : E) : ℂ := f x * (Real.exp (-‖x‖ ^ 2) : ℝ)
  let R (r : ℝ) : ℂ := (r : ℂ) ^ k * (Real.exp (-r ^ 2) : ℝ)
  have h0 (p : sphere (0 : E) 1 × Ioi (0 : ℝ)) :
      F ((homeomorphUnitSphereProd E).symm p) = f p.1 * R p.2 := by
    have h1 : (((homeomorphUnitSphereProd E).symm p : ({0}ᶜ : Set E)) : E) = p.2.1 • p.1.1 := rfl
    have h2 : ‖p.2.1 • p.1.1‖ = p.2.1 := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
        Real.norm_of_nonneg (le_of_lt p.2.2)]
    simp only [F, R]
    rw [h1, h2, hf _ _ p.2.2]
    ring
  calc ∫ x, F x ∂μ = ∫ x : ({(0)}ᶜ : Set E), F x.1 ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = ∫ p, f p.1 * R p.2 ∂μ.toSphere.prod (.volumeIoiPow (d - 1)) := by
        have h := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _) fun p ↦ f p.1.1 * R p.2.1
        refine Eq.trans (integral_congr_ae (.of_forall fun x ↦ ?_)) h
        have h1 := h0 (homeomorphUnitSphereProd E x)
        rwa [Homeomorph.symm_apply_apply] at h1
    _ = (∫ s : sphere (0 : E) 1, f s ∂μ.toSphere) *
          ∫ r : Ioi (0 : ℝ), R r ∂.volumeIoiPow (d - 1) :=
        integral_prod_mul (fun s : sphere (0 : E) 1 ↦ f s) fun r : Ioi (0 : ℝ) ↦ R r
    _ = _ := by
        congr 1
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul,
          integral_subtype_comap measurableSet_Ioi fun a ↦ Real.toNNReal (a ^ (d - 1)) • R a,
          radial, ← integral_complex_ofReal]
        · refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
          simp only [R]
          rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), Complex.real_smul]
          push_cast
          ring
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal

theorem radial_eq {d n : ℕ} (hd : 0 < d) :
    radial (2 * d) (2 * n) = (n + d - 1).factorial / 2 := by
  have h1 := integral_rpow_mul_exp_neg_rpow (p := 2) (q := ((2 * d - 1 + 2 * n : ℕ) : ℝ))
    (by norm_num) (by
      have : (0 : ℝ) ≤ ((2 * d - 1 + 2 * n : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith)
  have h2 : (((2 * d - 1 + 2 * n : ℕ) : ℝ) + 1) / 2 = ((n + d - 1 : ℕ) : ℝ) + 1 := by
    have h3 : 2 * d - 1 + 2 * n + 1 = 2 * (n + d - 1 + 1) := by omega
    have h4 : (((2 * d - 1 + 2 * n + 1 : ℕ)) : ℝ) = ((2 * (n + d - 1 + 1) : ℕ) : ℝ) :=
      congrArg Nat.cast h3
    push_cast at h4 ⊢
    linarith
  rw [h2, Real.Gamma_nat_eq_factorial] at h1
  rw [radial, ← one_div_mul_eq_div, ← h1]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp only [Real.rpow_natCast, Real.rpow_two]
  rw [pow_add, mul_assoc]

theorem radial_pos {d : ℕ} (hd : 0 < d) (n : ℕ) : 0 < radial (2 * d) (2 * n) := by
  rw [radial_eq hd]
  positivity

end Polar

/-! ### Monomials on the unit sphere of a hermitian space -/

section Sphere

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [MeasurableSpace W] [BorelSpace W] {ι : Type*} [Fintype ι]

/-- The function `∏ᵢ conj ⟨bᵢ, x⟩ ^ αᵢ ⟨bᵢ, x⟩ ^ βᵢ`. -/
def bimonomial (b : OrthonormalBasis ι ℂ W) (α β : ι → ℕ) (x : W) : ℂ :=
  ∏ i, (conj (b.repr x i) ^ α i * b.repr x i ^ β i)

omit [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℂ W] in
theorem continuous_bimonomial (b : OrthonormalBasis ι ℂ W) (α β : ι → ℕ) :
    Continuous (bimonomial b α β) := by
  have h (i : ι) : Continuous fun x ↦ b.repr x i :=
    ((EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).continuous).comp b.repr.continuous
  exact continuous_finsetProd _ fun i _ ↦
    ((Complex.continuous_conj.comp (h i)).pow _).mul ((h i).pow _)

omit [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℂ W] in
theorem bimonomial_smul (b : OrthonormalBasis ι ℂ W) (α β : ι → ℕ) (r : ℝ) (x : W) :
    bimonomial b α β (r • x) = (r : ℂ) ^ (∑ i, α i + ∑ i, β i) * bimonomial b α β x := by
  have h (i : ι) : b.repr (r • x) i = (r : ℂ) * b.repr x i := by
    rw [← Complex.coe_smul r x, map_smul]
    rfl
  simp only [bimonomial, h, map_mul, Complex.conj_ofReal]
  rw [pow_add, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by ring

/-- The coordinates of an orthonormal basis as a continuous linear equivalence with `ℂ^ι`. -/
def coordinates (b : OrthonormalBasis ι ℂ W) : W ≃L[ℝ] (ι → ℂ) :=
  ((b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ (ι → ℂ))).restrictScalars ℝ
    ).toContinuousLinearEquiv

omit [MeasurableSpace W] [BorelSpace W] in
theorem coordinates_apply (b : OrthonormalBasis ι ℂ W) (x : W) (i : ι) :
    coordinates b x i = b.repr x i := rfl

variable (μ : Measure W) [μ.IsAddHaarMeasure]

/-- The Gaussian integrals over `W` in the coordinates of an orthonormal basis. -/
theorem exists_integral_gauss (b : OrthonormalBasis ι ℂ W) [DecidableEq (ι → ℕ)] :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ α β : ι → ℕ,
      ∫ x, bimonomial b α β x * (Real.exp (-‖x‖ ^ 2) : ℝ) ∂μ =
        if α = β then c * ∏ i, ((α i).factorial : ℂ) else 0 := by
  let e := coordinates b
  have he := e.toHomeomorph.measurableEmbedding
  let ν : Measure (ι → ℂ) := μ.map e
  have : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  let c := Measure.addHaarScalarFactor ν volume
  have hc : ν = c • volume := Measure.isAddLeftInvariant_eq_smul ν volume
  have hc0 : c ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν volume).ne'
  refine ⟨(c : ℝ) * (π : ℂ) ^ Fintype.card ι, ?_, fun α β ↦ ?_⟩
  · refine mul_ne_zero ?_ (pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero))
    exact_mod_cast hc0
  have h1 (x : W) : bimonomial b α β x * (Real.exp (-‖x‖ ^ 2) : ℝ) =
      ∏ i, (conj (e x i) ^ α i * e x i ^ β i * (Real.exp (-‖e x i‖ ^ 2) : ℝ)) := by
    rw [Finset.prod_mul_distrib, bimonomial]
    congr 1
    rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib, ← b.repr.norm_map x,
      EuclideanSpace.norm_sq_eq]
    rfl
  simp only [h1]
  have h2 := he.integral_map (μ := μ) fun z : ι → ℂ ↦
    ∏ i, (conj (z i) ^ α i * z i ^ β i * (Real.exp (-‖z i‖ ^ 2) : ℝ))
  refine h2.symm.trans ?_
  change ∫ z, _ ∂ν = _
  rw [hc, integral_smul_nnreal_measure, prod_gauss, NNReal.smul_def, Complex.real_smul]
  split_ifs
  · rw [mul_assoc]
  · rw [mul_zero]

/-- **The integrals of the monomials over the unit sphere.** The constant `c` depends only on the
measure and on the basis. -/
theorem integral_sphere_monomials [Nontrivial W] (b : OrthonormalBasis ι ℂ W)
    [DecidableEq (ι → ℕ)] : ∃ c : ℂ, c ≠ 0 ∧ ∀ α β : ι → ℕ, ∑ i, α i = ∑ i, β i →
      ∫ s : sphere (0 : W) 1, bimonomial b α β s ∂μ.toSphere = if α = β then
        c * (∏ i, ((α i).factorial : ℂ)) / ((∑ i, α i + Fintype.card ι - 1).factorial : ℂ)
      else 0 := by
  obtain ⟨c, hc, h⟩ := exists_integral_gauss μ b
  have hd : Module.finrank ℝ W = 2 * Fintype.card ι := by
    rw [finrank_real_of_complex, Module.finrank_eq_card_basis b.toBasis]
  have hd0 : 0 < Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis b.toBasis]
    exact Module.finrank_pos
  refine ⟨c * 2, mul_ne_zero hc two_ne_zero, fun α β hαβ ↦ ?_⟩
  have h1 := integral_homogeneous μ (bimonomial b α β) (2 * ∑ i, α i) fun r x _ ↦ by
    rw [bimonomial_smul, ← hαβ, two_mul]
  rw [h, hd] at h1
  have h2 : (radial (2 * Fintype.card ι) (2 * ∑ i, α i) : ℂ) ≠ 0 := by
    exact_mod_cast (radial_pos hd0 _).ne'
  refine mul_right_cancel₀ h2 (h1.symm.trans ?_)
  split_ifs
  · rw [radial_eq hd0]
    push_cast
    have h3 : ((∑ i, α i + Fintype.card ι - 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    field_simp
  · rw [zero_mul]

end Sphere

end TopComb.SphereIntegrals
