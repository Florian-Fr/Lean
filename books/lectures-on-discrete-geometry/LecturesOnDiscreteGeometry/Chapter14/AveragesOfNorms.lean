module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Norm
public import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Chapter 14: Averages of norms on the sphere

J. Matoušek, *Lectures on Discrete Geometry*, Section 14.6, pp. 351–352.
-/

public section

open Finset MeasureTheory Metric TauCeti.Probability

open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

private theorem seminorm_le_average {E : Type*} [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E)
    (v : Fin n → E) (j : Fin n) :
    2 ^ n * p (v j) ≤ ∑ σ : Fin n → ℤˣ, p (∑ i, ((σ i : ℤ) : ℝ) • v i) := by
  classical
  let e : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
    Function.Involutive.toPerm (fun σ i => if i = j then σ i else -σ i) fun σ => by
      funext i
      by_cases h : i = j <;> simp [h]
  have he1 : ∀ σ, e σ j = σ j := fun σ => ite_eq_left rfl
  have he2 : ∀ σ i, i ≠ j → e σ i = -σ i := fun σ i hi => ite_eq_right hi
  have h1 : ∀ σ : Fin n → ℤˣ, 2 * p (v j) ≤
      p (∑ i, ((σ i : ℤ) : ℝ) • v i) + p (∑ i, ((e σ i : ℤ) : ℝ) • v i) := by
    intro σ
    refine le_trans (le_of_eq ?_) (map_add_le_add p _ _)
    have h2 : ∑ i, ((σ i : ℤ) : ℝ) • v i + ∑ i, ((e σ i : ℤ) : ℝ) • v i =
        (2 * ((σ j : ℤ) : ℝ)) • v j := by
      rw [← sum_add_distrib, sum_eq_single j]
      · rw [he1, two_mul, add_smul]
      · intro i _ hi
        simp [he2 σ i hi]
      · simp
    rw [h2, map_smul_eq_mul, Real.norm_eq_abs, abs_mul]
    rcases Int.units_eq_one_or (σ j) with h | h <;> simp [h]
  have h3 := sum_le_sum fun σ (_ : σ ∈ univ) => h1 σ
  rw [sum_add_distrib, Equiv.sum_comp e fun σ => p (∑ i, ((σ i : ℤ) : ℝ) • v i)] at h3
  have h4 : (Fintype.card (Fin n → ℤˣ) : ℝ) = 2 ^ n := by simp
  rw [sum_const, card_univ, nsmul_eq_mul, h4] at h3
  linarith

/-- **Lemma 14.6.3** (p. 351). For vectors `v_1, …, v_n` in a normed space the average of
`‖σ_1 v_1 + ⋯ + σ_n v_n‖` over all sequences of signs `σ_i ∈ {-1, 1}` is at least `max ‖v_i‖`. -/
theorem lemma_14_6_3 {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (v : Fin n → E)
    (j : Fin n) :
    ‖v j‖ ≤ 1 / 2 ^ n * ∑ σ : Fin n → ℤˣ, ‖∑ i, ((σ i : ℤ) : ℝ) • v i‖ := by
  have h := seminorm_le_average (normSeminorm ℝ E) v j
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
  exact h

/-- **The parallelotope is no worse than the cube** (p. 351). Let `u_1, …, u_n` be an orthonormal
basis of `ℝ^n`, `n ≥ 1`, and let `p` be a seminorm with `p(u_i) ≥ 1/2` for all `i`, such as the norm
given by the parallelotope `P`. The average of `p` on the sphere is at least the average of `f_C(x)
= 1/2 max |⟨u_i, x⟩|`, the norm given by the cube of side `4`. -/
theorem page_351_parallelotope [Nonempty (Fin n)]
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (hp : ∀ i, 1 / 2 ≤ p (u i)) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        1 / 2 * univ.sup' univ_nonempty (fun i => |⟪u i, (x : EuclideanSpace ℝ (Fin n))⟫|)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) ≤
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, p x
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  set μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hpc : Continuous p := p.continuous_of_finiteDimensional
  let R : (Fin n → ℤˣ) → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := fun σ =>
    u.repr.trans ((LinearIsometryEquiv.piLpCongrRight 2 fun i =>
      if σ i = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ).trans
        u.repr.symm)
  have hR : ∀ σ x, R σ x = ∑ i, ((σ i : ℤ) : ℝ) • (⟪u i, x⟫ • u i) := by
    intro σ x
    apply u.repr.injective
    ext i
    have h1 : u.repr (R σ x) i = ((σ i : ℤ) : ℝ) * ⟪u i, x⟫ := by
      rcases Int.units_eq_one_or (σ i) with h | h <;> simp [R, h, u.repr_apply_apply]
    rw [h1, u.repr_apply_apply]
    simp only [inner_sum, inner_smul_right]
    rw [sum_eq_single i]
    · simp [u.orthonormal.1 i]
    · intro k _ hk
      simp [u.orthonormal.2 hk.symm]
    · simp
  have hint : ∀ σ, Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => p (R σ x)) μ :=
    fun σ => Seminorm.integrable_seminorm_uniformSphereMeasure
      (p.comp (R σ).toLinearEquiv.toLinearMap)
  have hinv : ∀ σ, ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, p (R σ x) ∂μ =
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, p x ∂μ := by
    intro σ
    conv_rhs => rw [show μ = _ from ((R σ).map_uniformSphereMeasure).symm]
    exact (integral_map ((R σ).continuous.measurable.subtype_map _).aemeasurable
      (hpc.comp continuous_subtype_val).aestronglyMeasurable).symm
  have h2 : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      1 / 2 * univ.sup' univ_nonempty (fun i => |⟪u i, (x : EuclideanSpace ℝ (Fin n))⟫|) ≤
        (2 ^ n)⁻¹ * ∑ σ, p (R σ x) := by
    intro x
    obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin n))
      (fun i => |⟪u i, (x : EuclideanSpace ℝ (Fin n))⟫|)
    have h3 := seminorm_le_average p (fun i => ⟪u i, (x : EuclideanSpace ℝ (Fin n))⟫ • u i) j
    simp only [← hR] at h3
    rw [hj, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h3
    rw [map_smul_eq_mul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (hp j) (abs_nonneg _)
  refine (integral_mono_of_nonneg (.of_forall fun x => ?_)
    ((integrable_finsetSum univ fun σ _ => hint σ).const_mul (2 ^ n)⁻¹)
      (.of_forall h2)).trans (le_of_eq ?_)
  · obtain ⟨i⟩ := ‹Nonempty (Fin n)›
    exact mul_nonneg (by norm_num) ((abs_nonneg _).trans (le_sup' (fun i =>
      |⟪u i, (x : EuclideanSpace ℝ (Fin n))⟫|) (mem_univ i)))
  · rw [integral_const_mul, integral_finsetSum _ fun σ _ => hint σ]
    simp [hinv]

/-- **Lemma 14.6.4** (pp. 351–352). For all `n ≥ 1` the average of `f_C(x) = 1/2 max |x_i|` on the
unit sphere of `ℝ^n` is at least `c √(ln n / n)` with `c = 1/64`. -/
theorem lemma_14_6_4 [Nonempty (Fin n)] :
    1 / 64 * √(Real.log n / n) ≤ ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      1 / 2 * univ.sup' univ_nonempty (fun i => |(x : EuclideanSpace ℝ (Fin n)) i|)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  let p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)) :=
    (normSeminorm ℝ (Fin n → ℝ)).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
  have hp : ∀ x, p x = univ.sup' univ_nonempty (fun i => |x i|) := by
    intro x
    change ‖(WithLp.ofLp x : Fin n → ℝ)‖ = _
    refine le_antisymm ((pi_norm_le_iff_of_nonneg ?_).2 fun i => ?_) (sup'_le _ _ fun i _ => ?_)
    · obtain ⟨i⟩ := ‹Nonempty (Fin n)›
      exact (abs_nonneg _).trans (le_sup' (fun i => |x i|) (mem_univ i))
    · exact le_sup' (fun i => |x i|) (mem_univ i)
    · exact norm_le_pi_norm (WithLp.ofLp x) i
  have h := p.mul_sqrt_log_finrank_div_le_integral_seminorm_uniformSphereMeasure
    (EuclideanSpace.basisFun (Fin n) ℝ) zero_le_one (fun i => by
      refine le_trans ?_ ((le_sup' _ (mem_univ i)).trans_eq (hp _).symm)
      simp)
  simp only [hp, finrank_euclideanSpace_fin] at h
  rw [integral_const_mul]
  linarith

end LecturesOnDiscreteGeometry
