module

public import SymRestr.Polynomials
public import SymRestr.Lib.SphereIntegrals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Approximation on the sphere by a Jackson kernel

For a polynomial `p` in one variable the operator `ψ ↦ ∫ p(⟨u, v⟩) ψ(v) dv` maps continuous
functions on the unit sphere of `ℝᵏ` to restrictions of polynomials of degree at most `deg p`, and
it commutes with linear isometries. For the kernel
`j_ℓ(cos θ) = c_ℓ (sin((ℓ+1)θ/2) / sin(θ/2))^{2k}` it approximates functions whose derivatives along
great circles are `Γ`-Lipschitz up to an error of order `Γ ℓ⁻²`.

* `SymRestr.kernelOperator`: the operator for the polynomial `p`;
* `SymRestr.lemma_6_2`: **Lemma 6.2**;
* `SymRestr.lemma_6_2_forms`: the same approximation by the sum of a form of degree `2r` and a form
  of degree `2r + 1`, for `2r ≥ kℓ`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory RealInnerProductSpace Module

namespace SymRestr

variable {j k : ℕ}

/-! ### Operators given by polynomial kernels -/

/-- The restriction of a form to the unit sphere. -/
def sphereRestrict {a : ℕ} (Q : Form (EuclideanSpace ℝ (Fin k)) a) : C(USphere k, ℝ) :=
  Q.1.restrict _

theorem integral_kernel_eq_sum (p : Polynomial ℝ) {n : ℕ} (hn : p.natDegree < n)
    (ψ : C(USphere (j + 1), ℝ)) (u : USphere (j + 1)) :
    ∫ v, p.eval ⟪(u : EuclideanSpace ℝ (Fin (j + 1))), v⟫ * ψ v ∂sphereMeasure j =
      ∑ a ∈ Finset.range n, p.coeff a * moment a ψ u := by
  simp only [moment_apply, ← integral_const_mul]
  rw [← integral_finsetSum _ fun a _ =>
    (integrable_sphere (continuous_moment_apply a ψ _)).const_mul _]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [p.eval_eq_sum_range' hn, Finset.sum_mul, mul_assoc]

/-- The operator `ψ ↦ ∫ p(⟨u, v⟩) ψ(v) dv` on the continuous functions on the unit sphere, for a
polynomial `p`. -/
def kernelOperator (p : Polynomial ℝ) :
    C(USphere (j + 1), ℝ) →ₗ[ℝ] C(USphere (j + 1), ℝ) where
  toFun ψ := ∑ a ∈ Finset.range (p.natDegree + 1), p.coeff a • sphereRestrict (moment a ψ)
  map_add' ψ φ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [moment_add, ← smul_add]
    rfl
  map_smul' c ψ := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [moment_smul, smul_comm]
    rfl

theorem kernelOperator_eq_sum (p : Polynomial ℝ) (ψ : C(USphere (j + 1), ℝ))
    (u : USphere (j + 1)) : kernelOperator p ψ u =
      ∑ a ∈ Finset.range (p.natDegree + 1), p.coeff a * moment a ψ u := by
  change (∑ a ∈ _, _ : C(USphere (j + 1), ℝ)) u = _
  rw [ContinuousMap.sum_apply]
  rfl

theorem kernelOperator_apply (p : Polynomial ℝ) (ψ : C(USphere (j + 1), ℝ))
    (u : USphere (j + 1)) : kernelOperator p ψ u =
      ∫ v, p.eval ⟪(u : EuclideanSpace ℝ (Fin (j + 1))), v⟫ * ψ v ∂sphereMeasure j := by
  rw [kernelOperator_eq_sum, integral_kernel_eq_sum p (Nat.lt_succ_self _)]

/-- The operator commutes with linear isometries. -/
theorem kernelOperator_comp (p : Polynomial ℝ) (ψ : C(USphere (j + 1), ℝ))
    (g : EuclideanSpace ℝ (Fin (j + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (j + 1))) :
    kernelOperator p (ψ.comp (sphereMap g)) = (kernelOperator p ψ).comp (sphereMap g) := by
  ext u
  rw [ContinuousMap.comp_apply, kernelOperator_eq_sum, kernelOperator_eq_sum]
  simp only [moment_comp, coe_sphereMap]

/-- The values of the operator are restrictions of polynomials of degree at most `deg p`. -/
theorem exists_polynomial_kernelOperator (p : Polynomial ℝ) (ψ : C(USphere (j + 1), ℝ)) :
    ∃ q : MvPolynomial (Fin (j + 1)) ℝ, q.totalDegree ≤ p.natDegree ∧
      ∀ u : USphere (j + 1), kernelOperator p ψ u =
        MvPolynomial.eval (u : EuclideanSpace ℝ (Fin (j + 1))) q := by
  choose q hq hq' using fun a => mem_formSpace_iff_polynomial.1 (moment a ψ).2
  refine ⟨∑ a ∈ Finset.range (p.natDegree + 1), MvPolynomial.C (p.coeff a) * q a, ?_, fun u => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun a ha => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (hq a).totalDegree_le.trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))
  · rw [kernelOperator_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, MvPolynomial.eval_C, ← hq']

/-! ### Second differences along great circles -/

/-- If the derivative of `h` is `Γ`-Lipschitz, then `|h(t) + h(-t) - 2h(0)| ≤ 2Γt²`. -/
theorem abs_second_difference_le {h h' : ℝ → ℝ} {Γ : ℝ} (hd : ∀ t, HasDerivAt h (h' t) t)
    (hL : ∀ t t', |h' t - h' t'| ≤ Γ * |t - t'|) {t : ℝ} (ht : 0 ≤ t) :
    |h t + h (-t) - 2 * h 0| ≤ 2 * Γ * t ^ 2 := by
  have hΓ : 0 ≤ Γ := by simpa using (abs_nonneg _).trans (hL 1 0)
  have h1 (s : ℝ) : HasDerivAt (fun s => h s + h (-s)) (h' s - h' (-s)) s := by
    have h2 := (hd s).add ((hd (-s)).comp s (hasDerivAt_neg s))
    convert! h2 using 1
    ring
  have h3 := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * Γ * t)
    (fun s _ => (h1 s).hasDerivWithinAt) (fun s hs => by
      refine (hL s (-s)).trans ?_
      rw [sub_neg_eq_add, abs_of_nonneg (by linarith [hs.1])]
      nlinarith [hs.2]) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht, neg_zero] at h3
  calc _ = |h t + h (-t) - (h 0 + h 0)| := by ring_nf
    _ ≤ _ := h3.trans (le_of_eq (by ring))

/-- For unit vectors `u`, `v` in dimension at least `2` there is a great circle through `u` with
`v = cos θ u + sin θ w`, `θ ∈ [0, π]`. -/
theorem exists_greatCircle (hk : 2 ≤ k) (u v : USphere k) :
    ∃ (w : EuclideanSpace ℝ (Fin k)), ‖w‖ = 1 ∧ ⟪(u : EuclideanSpace ℝ (Fin k)), w⟫ = 0 ∧
      (v : EuclideanSpace ℝ (Fin k)) = Real.cos (Real.arccos ⟪(u : EuclideanSpace ℝ (Fin k)), v⟫) •
        (u : EuclideanSpace ℝ (Fin k)) +
          Real.sin (Real.arccos ⟪(u : EuclideanSpace ℝ (Fin k)), v⟫) • w := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 := norm_eq_of_mem_sphere u
  have hv : ‖(v : EuclideanSpace ℝ (Fin k))‖ = 1 := norm_eq_of_mem_sphere v
  set t := ⟪(u : EuclideanSpace ℝ (Fin k)), v⟫ with ht
  have h := abs_real_inner_le_norm (u : EuclideanSpace ℝ (Fin k)) v
  rw [hu, hv, one_mul, abs_le] at h
  set z := (v : EuclideanSpace ℝ (Fin k)) - t • (u : EuclideanSpace ℝ (Fin k)) with hz
  have huz : ⟪(u : EuclideanSpace ℝ (Fin k)), z⟫ = 0 := by
    rw [hz, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, ← ht]
    ring
  have hzn : ‖z‖ ^ 2 = 1 - t ^ 2 := by
    rw [hz, norm_sub_sq_real, inner_smul_right, real_inner_comm, ← ht, norm_smul, hu, hv,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  rw [Real.cos_arccos h.1 h.2, Real.sin_arccos, ← hzn, Real.sqrt_sq (norm_nonneg z)]
  by_cases h0 : z = 0
  · obtain ⟨w, hw, hw0⟩ : ∃ w ∈ (ℝ ∙ (u : EuclideanSpace ℝ (Fin k)))ᗮ, w ≠ 0 := by
      refine Submodule.exists_mem_ne_zero_of_ne_bot fun hbot => ?_
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : EuclideanSpace ℝ (Fin k)))
      have h2 := finrank_span_le_card (R := ℝ) {(u : EuclideanSpace ℝ (Fin k))}
      rw [hbot, finrank_bot, finrank_euclideanSpace_fin] at h1
      simp at h2
      omega
    refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw0, ?_, ?_⟩
    · rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw, mul_zero]
    · rw [h0, norm_zero, zero_smul, add_zero]
      exact sub_eq_zero.1 h0
  · refine ⟨‖z‖⁻¹ • z, norm_smul_inv_norm h0, by rw [inner_smul_right, huz, mul_zero], ?_⟩
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul, hz]
    abel

/-- The second difference of `ψ` at `u` is at most `10 Γ (1 - ⟨u, v⟩)`. -/
theorem abs_reflection_difference_le (hk : 2 ≤ k) {ψ : C(USphere k, ℝ)} {Γ : ℝ}
    (hψ : HasLipschitzCircleDeriv Γ ψ) (u v : USphere k) :
    |ψ v + ψ (sphereMap (Submodule.reflection (ℝ ∙ (u : EuclideanSpace ℝ (Fin k)))) v) - 2 * ψ u| ≤
      10 * Γ * (1 - ⟪(u : EuclideanSpace ℝ (Fin k)), v⟫) := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 := norm_eq_of_mem_sphere u
  obtain ⟨w, hw, huw, hv⟩ := exists_greatCircle hk u v
  have h := abs_real_inner_le_norm (u : EuclideanSpace ℝ (Fin k)) v
  rw [hu, norm_eq_of_mem_sphere, one_mul, abs_le] at h
  set t := ⟪(u : EuclideanSpace ℝ (Fin k)), v⟫ with ht
  set θ := Real.arccos t with hθ
  obtain ⟨ψ', hd, hL⟩ := hψ u w hu hw huw
  have hΓ : 0 ≤ Γ := by simpa using (abs_nonneg _).trans (hL 1 0)
  have h1 := abs_second_difference_le hd hL (Real.arccos_nonneg t)
  have hv1 : greatCircle hu hw huw θ = v := Subtype.ext hv.symm
  have hv2 : greatCircle hu hw huw (-θ) =
      sphereMap (Submodule.reflection (ℝ ∙ (u : EuclideanSpace ℝ (Fin k)))) v := by
    refine Subtype.ext ?_
    rw [coe_sphereMap, hv, map_add, map_smul, map_smul, coe_greatCircle,
      Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _),
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
        (Submodule.mem_orthogonal_singleton_iff_inner_right.2 huw), Real.cos_neg, Real.sin_neg,
      smul_neg, neg_smul]
  have hv0 : greatCircle hu hw huw 0 = u := Subtype.ext (by simp [coe_greatCircle])
  rw [hv1, hv2, hv0] at h1
  refine h1.trans ?_
  have h2 := Real.cos_le_one_sub_mul_cos_sq (x := θ) (by
    rw [abs_of_nonneg (Real.arccos_nonneg t)]; exact Real.arccos_le_pi t)
  rw [hθ, Real.cos_arccos h.1 h.2, ← hθ] at h2
  have hπ : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h3 : θ ^ 2 ≤ 5 * (1 - t) := by
    have h4 : θ ^ 2 = Real.pi ^ 2 / 2 * (2 / Real.pi ^ 2 * θ ^ 2) := by field_simp
    rw [h4]
    calc _ ≤ Real.pi ^ 2 / 2 * (1 - t) := by gcongr; linarith
      _ ≤ _ := by nlinarith [h.2]
  calc 2 * Γ * θ ^ 2 ≤ 2 * Γ * (5 * (1 - t)) := by gcongr
    _ = _ := by ring

/-! ### Lemma 6.2 -/

/-- The normalized Jackson kernel `j_ℓ`, as a polynomial in `cos θ`. -/
def jacksonPolynomial (j ℓ : ℕ) : Polynomial ℝ :=
  Polynomial.C (∫ v, (fejer (ℓ + 1)).eval ⟪(spherePole j : EuclideanSpace ℝ (Fin (j + 1))), v⟫ ^
    (j + 1) ∂sphereMeasure j)⁻¹ * fejer (ℓ + 1) ^ (j + 1)

theorem natDegree_jacksonPolynomial_le (j ℓ : ℕ) :
    (jacksonPolynomial j ℓ).natDegree ≤ (j + 1) * ℓ :=
  (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans
    (Nat.mul_le_mul_left _ (natDegree_fejer_le (ℓ + 1))))

/-- The error of the approximation by the Jackson kernel. -/
theorem exists_norm_jackson_sub_le (hj : 0 < j) : ∃ J : ℝ, 0 < J ∧ ∀ (ℓ : ℕ), 1 ≤ ℓ →
    ∀ (ψ : C(USphere (j + 1), ℝ)) (Γ : ℝ), HasLipschitzCircleDeriv Γ ψ → ∀ u,
      |kernelOperator (jacksonPolynomial j ℓ) ψ u - ψ u| ≤ J * Γ / (ℓ : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_integral_fejer_le hj
  refine ⟨5 * C, by positivity, fun ℓ hℓ ψ Γ hψ u => ?_⟩
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  obtain ⟨hpos, hle⟩ := h (ℓ + 1) ℓ.succ_pos u
  have hbase : ∫ v, (fejer (ℓ + 1)).eval ⟪(spherePole j : EuclideanSpace ℝ (Fin (j + 1))), v⟫ ^
      (j + 1) ∂sphereMeasure j = ∫ v, (fejer (ℓ + 1)).eval
        ⟪(u : EuclideanSpace ℝ (Fin (j + 1))), v⟫ ^ (j + 1) ∂sphereMeasure j := by
    obtain ⟨g, rfl⟩ := exists_sphereMap_eq (spherePole j) u
    have hc : Continuous fun v : USphere (j + 1) => (fejer (ℓ + 1)).eval
        ⟪(sphereMap g (spherePole j) : EuclideanSpace ℝ (Fin (j + 1))), v⟫ ^ (j + 1) :=
      (continuous_eval_inner _ _).pow _
    rw [← integral_comp_sphereMap hc g]
    simp only [coe_sphereMap, g.inner_map_map]
  set I := ∫ v, (fejer (ℓ + 1)).eval ⟪(u : EuclideanSpace ℝ (Fin (j + 1))), v⟫ ^ (j + 1)
    ∂sphereMeasure j with hI
  let F : USphere (j + 1) → ℝ := fun v =>
    (fejer (ℓ + 1)).eval ⟪(u : EuclideanSpace ℝ (Fin (j + 1))), v⟫ ^ (j + 1)
  have hF : Continuous F := (continuous_eval_inner _ u).pow _
  have hF0 (v) : 0 ≤ F v :=
    pow_nonneg (fejer_nonneg _ (inner_sphere_mem u v).1 (inner_sphere_mem u v).2) _
  let g := Submodule.reflection (ℝ ∙ (u : EuclideanSpace ℝ (Fin (j + 1))))
  have hFg (v) : F (sphereMap g v) = F v := by
    have h1 : g (u : EuclideanSpace ℝ (Fin (j + 1))) = u :=
      Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
    simp only [F, coe_sphereMap]
    conv_lhs => rw [← h1, g.inner_map_map]
  have h1 : kernelOperator (jacksonPolynomial j ℓ) ψ u = I⁻¹ * ∫ v, F v * ψ v ∂sphereMeasure j := by
    rw [kernelOperator_apply, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [jacksonPolynomial, hbase, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, F, mul_assoc]
  have h2 : ∫ v, F v * ψ (sphereMap g v) ∂sphereMeasure j = ∫ v, F v * ψ v ∂sphereMeasure j := by
    have hc : Continuous fun v => F v * ψ v := hF.mul ψ.continuous
    rw [← integral_comp_sphereMap hc g]
    simp only [hFg]
  have hi1 := integrable_sphere (hF.mul ψ.continuous)
  have hi2 := integrable_sphere (hF.mul (ψ.continuous.comp (sphereMap g).continuous))
  have hi3 := (integrable_sphere hF).mul_const (2 * ψ u)
  have h3 : ∫ v, F v * (ψ v + ψ (sphereMap g v) - 2 * ψ u) ∂sphereMeasure j =
      2 * (∫ v, F v * ψ v ∂sphereMeasure j) - I * (2 * ψ u) := by
    have h4 : (fun v => F v * (ψ v + ψ (sphereMap g v) - 2 * ψ u)) =
        fun v => (F v * ψ v + F v * ψ (sphereMap g v)) - F v * (2 * ψ u) := by
      funext v
      ring
    rw [h4]
    refine (integral_sub (hi1.add hi2) hi3).trans ?_
    rw [integral_mul_const]
    congr 1
    refine (integral_add hi1 hi2).trans ?_
    rw [two_mul]
    congr 1
  have hb (v) : ‖F v * (ψ v + ψ (sphereMap g v) - 2 * ψ u)‖ ≤
      10 * Γ * (F v * (1 - ⟪(u : EuclideanSpace ℝ (Fin (j + 1))), v⟫)) := by
    rw [norm_mul, Real.norm_of_nonneg (hF0 v), Real.norm_eq_abs]
    calc _ ≤ F v * (10 * Γ * (1 - ⟪(u : EuclideanSpace ℝ (Fin (j + 1))), v⟫)) :=
          mul_le_mul_of_nonneg_left (abs_reflection_difference_le (by omega) hψ u v) (hF0 v)
      _ = _ := by ring
  have hΓ : 0 ≤ Γ := by
    obtain ⟨w, hw, huw, -⟩ := exists_greatCircle (by omega) u u
    obtain ⟨ψ', -, hL⟩ := hψ u w (norm_eq_of_mem_sphere u) hw huw
    simpa using (abs_nonneg _).trans (hL 1 0)
  have h5 := norm_integral_le_of_norm_le ((integrable_sphere (hF.mul
    (continuous_const.sub (continuous_const.inner continuous_subtype_val)))).const_mul (10 * Γ))
    (.of_forall hb)
  rw [h3, integral_const_mul, Real.norm_eq_abs] at h5
  have h6 : kernelOperator (jacksonPolynomial j ℓ) ψ u - ψ u =
      I⁻¹ / 2 * (2 * (∫ v, F v * ψ v ∂sphereMeasure j) - I * (2 * ψ u)) := by
    rw [h1]
    field_simp
  rw [h6, abs_mul, abs_of_pos (by positivity)]
  have h7 : C / ((ℓ + 1 : ℕ) : ℝ) ^ 2 ≤ C / (ℓ : ℝ) ^ 2 := by
    gcongr
    exact Nat.le_succ ℓ
  calc _ ≤ I⁻¹ / 2 * (10 * Γ * (C / (ℓ : ℝ) ^ 2 * I)) := by
        gcongr
        refine h5.trans ?_
        gcongr
        exact hle.trans (by gcongr)
    _ = 5 * C * Γ / (ℓ : ℝ) ^ 2 := by field_simp; ring

/-- **Lemma 6.2.** For `k ≥ 2` there is a constant `J` such that for every `ℓ ≥ 1` there is a linear
operator `𝒜` on the continuous functions on the unit sphere of `ℝᵏ` that commutes with the linear
isometries of `ℝᵏ`, whose values are restrictions of polynomials of degree at most `kℓ`, and with
`‖𝒜ψ - ψ‖ ≤ J Γ ℓ⁻²` for every function `ψ` whose derivative along every unit-speed great circle is
`Γ`-Lipschitz. -/
theorem lemma_6_2 (hk : 2 ≤ k) : ∃ J : ℝ, 0 < J ∧ ∀ ℓ : ℕ, 1 ≤ ℓ →
    ∃ 𝒜 : C(USphere k, ℝ) →ₗ[ℝ] C(USphere k, ℝ),
      (∀ (g : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) (ψ : C(USphere k, ℝ)),
        𝒜 (ψ.comp (sphereMap g)) = (𝒜 ψ).comp (sphereMap g)) ∧
      (∀ ψ, ∃ q : MvPolynomial (Fin k) ℝ, q.totalDegree ≤ k * ℓ ∧
        ∀ u : USphere k, 𝒜 ψ u = MvPolynomial.eval (u : EuclideanSpace ℝ (Fin k)) q) ∧
      ∀ (ψ : C(USphere k, ℝ)) (Γ : ℝ), HasLipschitzCircleDeriv Γ ψ →
        ‖𝒜 ψ - ψ‖ ≤ J * Γ / (ℓ : ℝ) ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨J, hJ, h⟩ := exists_norm_jackson_sub_le (j := j) (by omega)
  refine ⟨J, hJ, fun ℓ hℓ => ⟨kernelOperator (jacksonPolynomial j ℓ),
    fun g ψ => kernelOperator_comp _ ψ g, fun ψ => ?_, fun ψ Γ hψ => ?_⟩⟩
  · obtain ⟨q, hq, hq'⟩ := exists_polynomial_kernelOperator (jacksonPolynomial j ℓ) ψ
    exact ⟨q, hq.trans (natDegree_jacksonPolynomial_le j ℓ), hq'⟩
  · have h1 := h ℓ hℓ ψ Γ hψ
    exact (ContinuousMap.norm_le _ ((abs_nonneg _).trans (h1 (spherePole j)))).2 h1

/-! ### The even and the odd part as forms -/

/-- The form `y ↦ |y|²ʳ Q(y)`. -/
def raise {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {a d : ℕ} (Q : Form V a) (r : ℕ) (h : a + 2 * r = d) : Form V d :=
  ⟨Q.1 * (roundForm V r).1, h ▸ mul_mem_formSpace Q.2 (roundForm V r).2⟩

theorem raise_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {a d : ℕ} (Q : Form V a) (r : ℕ) (h : a + 2 * r = d) (y : V) :
    raise Q r h y = Q y * ‖y‖ ^ (2 * r) :=
  congrArg (Q y * ·) (roundForm_apply r y)

/-- The form of degree `2r` or `2r + 1` (for `e = 0` or `e = 1`) that agrees on the sphere with the
even or odd part of the polynomial `∫ p(⟨y, v⟩) ψ(v) dv`, if `deg p ≤ 2r + 1`. -/
def parityForm (p : Polynomial ℝ) (r e : ℕ) (ψ : C(USphere (j + 1), ℝ)) :
    Form (EuclideanSpace ℝ (Fin (j + 1))) (2 * r + e) :=
  ∑ b : Fin (r + 1), p.coeff (2 * b + e) • raise (moment (2 * b + e) ψ) (r - b) (by omega)

theorem parityForm_apply (p : Polynomial ℝ) (r e : ℕ) (ψ : C(USphere (j + 1), ℝ))
    (y : EuclideanSpace ℝ (Fin (j + 1))) : parityForm p r e ψ y =
      ∑ b : Fin (r + 1), p.coeff (2 * b + e) * (moment (2 * b + e) ψ y * ‖y‖ ^ (2 * (r - b))) := by
  let ev : Form (EuclideanSpace ℝ (Fin (j + 1))) (2 * r + e) →ₗ[ℝ] ℝ :=
    { toFun := fun Q => Q y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change ev (parityForm p r e ψ) = _
  rw [parityForm, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul,
    ← raise_apply _ _ (by omega : 2 * (b : ℕ) + e + 2 * (r - b) = 2 * r + e)]
  rfl

theorem sum_range_two_mul (f : ℕ → ℝ) (r : ℕ) :
    ∑ a ∈ Finset.range (2 * r), f a = ∑ b ∈ Finset.range r, (f (2 * b) + f (2 * b + 1)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Finset.sum_range_succ _ r, ← ih, mul_add, mul_one, Finset.sum_range_succ,
      Finset.sum_range_succ, add_assoc]

/-- **Lemma 6.2 for forms.** For `k ≥ 2` there is a constant `J` such that for all `ℓ ≥ 1` and
`2r ≥ kℓ` there are maps `P₀`, `P₁` from the continuous functions on the unit sphere of `ℝᵏ` to the
forms of degree `2r` and `2r + 1` that commute with linear isometries, depend continuously on the
function, and satisfy `|P₀ψ + P₁ψ - ψ| ≤ J Γ ℓ⁻²` on the sphere for every function `ψ` whose
derivative along every unit-speed great circle is `Γ`-Lipschitz. -/
theorem lemma_6_2_forms (hk : 2 ≤ k) : ∃ J : ℝ, 0 < J ∧ ∀ ℓ r : ℕ, 1 ≤ ℓ → k * ℓ ≤ 2 * r →
    ∃ P : ∀ e : Fin 2, C(USphere k, ℝ) → Form (EuclideanSpace ℝ (Fin k)) (2 * r + e),
      (∀ e (g : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) ψ y,
        P e (ψ.comp (sphereMap g)) y = P e ψ (g y)) ∧
      (∀ e, Continuous (P e)) ∧
      ∀ (ψ : C(USphere k, ℝ)) (Γ : ℝ), HasLipschitzCircleDeriv Γ ψ → ∀ u : USphere k,
        |P 0 ψ u + P 1 ψ u - ψ u| ≤ J * Γ / (ℓ : ℝ) ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨J, hJ, h⟩ := exists_norm_jackson_sub_le (j := j) (by omega)
  refine ⟨J, hJ, fun ℓ r hℓ hr => ⟨fun e ψ => parityForm (jacksonPolynomial j ℓ) r e ψ,
    fun e g ψ y => ?_, fun e => ?_, fun ψ Γ hψ u => ?_⟩⟩
  · rw [parityForm_apply, parityForm_apply]
    simp only [moment_comp, g.norm_map]
  · refine Form.continuous_of_apply fun y => ?_
    simp only [parityForm_apply]
    exact continuous_finsetSum _ fun b _ =>
      continuous_const.mul ((continuous_moment _ y).mul continuous_const)
  · refine le_trans (le_of_eq ?_) (h ℓ hℓ ψ Γ hψ u)
    congr 2
    have hd : (jacksonPolynomial j ℓ).natDegree < 2 * (r + 1) :=
      (natDegree_jacksonPolynomial_le j ℓ).trans_lt (by omega)
    rw [kernelOperator_apply, integral_kernel_eq_sum _ hd, sum_range_two_mul,
      Finset.sum_add_distrib, parityForm_apply, parityForm_apply]
    simp only [norm_eq_of_mem_sphere, one_pow, mul_one, Finset.sum_range, Fin.val_zero,
      Fin.val_one, add_zero]
    rfl

end SymRestr
