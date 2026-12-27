module

public import TopComb.MassPartition.FourHyperplanes.WalshIntegrals
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic

/-!
# Gaussian integrals of sign products against homogeneous polynomials

Let `q₀, …, q_{d-1}` be an orthonormal basis of `ℝ^d`, let `A` be an `n`-linear form on `ℝ^d`, and
let `b > 0`. The integral of `∏_{i ∈ I} sign ⟪qᵢ, x⟫ · A(x, …, x)` against `exp(-b‖x‖²)`

* vanishes if `n < |I|` (`integral_signProd_mul_multilinear_eq_zero_of_lt`),
* vanishes if `n + |I|` is odd (`integral_signProd_mul_multilinear_eq_zero_of_odd`),
* is `∑_σ A(q_{f(σ 0)}, …, q_{f(σ (n-1))})` times a positive constant if `I` is the image of an
  injective map `f` on `n` indices (`integral_signProd_mul_multilinear`,
  `integral_prod_abs_inner_mul_exp_pos`).

The first two statements use the reflections `qᵢ ↦ -qᵢ` and `x ↦ -x`, the third one the expansion of
`A(x, …, x)` in the basis `q`. This is the computation of the Walsh coefficients in Section 2 of
arXiv:2608.23312.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Nat

namespace TopComb.MassPartition

variable {d n : ℕ}

/-! ### Integrability -/

/-- `exp(-b‖x‖²)` is integrable on a finite-dimensional real inner product space. -/
theorem integrable_exp_neg_mul_norm_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {b : ℝ} (hb : 0 < b) :
    Integrable fun x : V => Real.exp (-b * ‖x‖ ^ 2) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V)
    (show 0 < (b : ℂ).re from hb) 0 0).norm
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [Complex.norm_exp]
  congr 1
  simp only [zero_mul, add_zero]
  norm_cast

/-- A power is dominated by a Gaussian exponential: `rⁿ ≤ C exp(b r²)` for `r ≥ 0`. -/
theorem exists_pow_le_mul_exp {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → r ^ n ≤ C * Real.exp (b * r ^ 2) := by
  refine ⟨1 + (n ! : ℝ) * (1 / b) ^ n, by positivity, fun r hr => ?_⟩
  have h1 : (1 : ℝ) ≤ Real.exp (b * r ^ 2) := Real.one_le_exp (by positivity)
  have h2 : (b * r ^ 2) ^ n ≤ n ! * Real.exp (b * r ^ 2) := by
    have := Real.pow_div_factorial_le_exp (x := b * r ^ 2) (by positivity) n
    rwa [div_le_iff₀' (by positivity)] at this
  have h3 : (r ^ 2) ^ n ≤ (n ! : ℝ) * (1 / b) ^ n * Real.exp (b * r ^ 2) := by
    calc (r ^ 2) ^ n = (1 / b) ^ n * (b * r ^ 2) ^ n := by
          rw [← mul_pow, ← mul_assoc, one_div_mul_cancel hb.ne', one_mul]
      _ ≤ (1 / b) ^ n * (n ! * Real.exp (b * r ^ 2)) := by gcongr
      _ = _ := by ring
  have h4 : r ^ n ≤ 1 + (r ^ 2) ^ n := by
    rcases le_total r 1 with h | h
    · exact (pow_le_one₀ hr h).trans (le_add_of_nonneg_right (by positivity))
    · refine (pow_le_pow_left₀ hr (by nlinarith : r ≤ r ^ 2) n).trans ?_
      linarith
  linarith

/-- `‖x‖ⁿ exp(-b‖x‖²)` is integrable. -/
theorem integrable_norm_pow_mul_exp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable fun x : V => ‖x‖ ^ n * Real.exp (-b * ‖x‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_pow_le_mul_exp (half_pos hb) n
  refine ((integrable_exp_neg_mul_norm_sq (V := V) (half_pos hb)).const_mul C).mono'
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖x‖ ^ n * Real.exp (-b * ‖x‖ ^ 2)
      ≤ C * Real.exp (b / 2 * ‖x‖ ^ 2) * Real.exp (-b * ‖x‖ ^ 2) := by
        gcongr; exact h _ (norm_nonneg _)
    _ = C * Real.exp (-(b / 2) * ‖x‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- A measurable function bounded by `C‖x‖ⁿ` is integrable against `exp(-b‖x‖²)`. -/
theorem integrable_mul_exp_of_le_norm_pow {b : ℝ} (hb : 0 < b) {g : E d → ℝ} (hg : Measurable g)
    {C : ℝ} (n : ℕ) (h : ∀ x, |g x| ≤ C * ‖x‖ ^ n) :
    Integrable fun x : E d => g x * Real.exp (-b * ‖x‖ ^ 2) := by
  refine ((integrable_norm_pow_mul_exp (V := E d) hb n).const_mul C).mono'
    (hg.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_assoc]
  gcongr
  exact h x

/-! ### Reflections -/

/-- The reflection in the hyperplane orthogonal to `qᵢ` changes the sign of the coordinate `i`. -/
theorem inner_reflection_basis (q : OrthonormalBasis (Fin d) ℝ (E d)) (i j : Fin d) (x : E d) :
    inner ℝ (q j) ((ℝ ∙ q i)ᗮ.reflection x) =
      if j = i then -inner ℝ (q j) x else inner ℝ (q j) x := by
  have h : inner ℝ (q j) ((ℝ ∙ q i)ᗮ.reflection x) =
      inner ℝ ((ℝ ∙ q i)ᗮ.reflection (q j)) x := by
    rw [LinearIsometryEquiv.inner_map_eq_flip, Submodule.reflection_symm]
  rw [h]
  split_ifs with hji
  · rw [hji, Submodule.reflection_orthogonalComplement_singleton_eq_neg, inner_neg_left]
  · rw [Submodule.reflection_mem_subspace_eq_self]
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact q.orthonormal.2 (Ne.symm hji)

theorem signProd_zero_right (I : Finset (Fin n)) (u : Fin n → E d) (x : E d) :
    signProd I u 0 x = ∏ i ∈ I, Real.sign (inner ℝ (u i) x) := by
  simp [signProd]

/-- If `i ∈ I` and `G` is invariant under the reflection `qᵢ ↦ -qᵢ`, then the integral of `G`
against the sign product over `I` vanishes. -/
theorem integral_signProd_mul_eq_zero_of_reflection (q : OrthonormalBasis (Fin d) ℝ (E d))
    {I : Finset (Fin d)} {i : Fin d} (hi : i ∈ I) {G : E d → ℝ}
    (hG : ∀ x, G ((ℝ ∙ q i)ᗮ.reflection x) = G x) :
    ∫ x, signProd I q 0 x * G x = 0 := by
  set R := (ℝ ∙ q i)ᗮ.reflection
  have hs : ∀ x, signProd I q 0 (R x) = -signProd I q 0 x := fun x => by
    rw [signProd_zero_right, signProd_zero_right, ← Finset.mul_prod_erase I _ hi,
      ← Finset.mul_prod_erase I _ hi, inner_reflection_basis, ite_eq_left rfl, Real.sign_neg,
      neg_mul]
    congr 2
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [inner_reflection_basis, ite_eq_right (Finset.ne_of_mem_erase hj)]
  have h := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    fun x => signProd I q 0 x * G x
  simp only [hs, hG, neg_mul, integral_neg] at h
  linarith

/-- If `G(-x) = (-1)^m G(x)` and `|I| + m` is odd, then the integral of `G` against the sign product
over `I` vanishes. -/
theorem integral_signProd_mul_eq_zero_of_odd (u : Fin n → E d) {I : Finset (Fin n)} {m : ℕ}
    (hm : Odd (I.card + m)) {G : E d → ℝ} (hG : ∀ x, G (-x) = (-1) ^ m * G x) :
    ∫ x, signProd I u 0 x * G x = 0 := by
  have hs : ∀ x, signProd I u 0 (-x) = (-1) ^ I.card * signProd I u 0 x := fun x => by
    simp only [signProd_zero_right, inner_neg_right, Real.sign_neg]
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    simp
  have h := integral_neg_eq_self (fun x => signProd I u 0 x * G x) (volume : Measure (E d))
  have h' : ∀ x, signProd I u 0 (-x) * G (-x) = -(signProd I u 0 x * G x) := fun x => by
    rw [hs, hG]
    have := hm.neg_one_pow (α := ℝ)
    rw [pow_add] at this
    linear_combination (signProd I u 0 x * G x) * this
  simp only [h', integral_neg] at h
  linarith

/-! ### Multilinear forms -/

theorem abs_multilinear_diag_le (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E d) ℝ)
    (x : E d) : |A fun _ => x| ≤ ‖A‖ * ‖x‖ ^ n := by
  simpa using A.le_opNorm fun _ => x

theorem continuous_multilinear_diag (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E d) ℝ) :
    Continuous fun x : E d => A fun _ => x :=
  A.cont.comp (continuous_pi fun _ => continuous_id)

/-- The expansion of `A(x, …, x)` in an orthonormal basis. -/
theorem multilinear_diag_eq_sum (q : OrthonormalBasis (Fin d) ℝ (E d))
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E d) ℝ) (x : E d) :
    (A fun _ => x) =
      ∑ f : Fin n → Fin d, (∏ l, inner ℝ (q (f l)) x) * A fun l => q (f l) := by
  conv_lhs => rw [← q.sum_repr' x]
  rw [A.map_sum]
  exact Finset.sum_congr rfl fun f _ => by rw [A.map_smul_univ, smul_eq_mul]

theorem abs_prod_inner_le (q : OrthonormalBasis (Fin d) ℝ (E d)) (f : Fin n → Fin d) (x : E d) :
    |∏ l, inner ℝ (q (f l)) x| ≤ 1 * ‖x‖ ^ n := by
  rw [Finset.abs_prod, one_mul]
  calc ∏ l, |inner ℝ (q (f l)) x| ≤ ∏ _l : Fin n, ‖x‖ :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => by
          simpa using abs_real_inner_le_norm (q (f l)) x
    _ = ‖x‖ ^ n := by simp

theorem integral_signProd_mul_multilinear_eq_sum (q : OrthonormalBasis (Fin d) ℝ (E d))
    (I : Finset (Fin d)) (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E d) ℝ) {b : ℝ}
    (hb : 0 < b) :
    ∫ x, signProd I q 0 x * ((A fun _ => x) * Real.exp (-b * ‖x‖ ^ 2)) =
      ∑ f : Fin n → Fin d, (∫ x, signProd I q 0 x *
        ((∏ l, inner ℝ (q (f l)) x) * Real.exp (-b * ‖x‖ ^ 2))) * A fun l => q (f l) := by
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [multilinear_diag_eq_sum q A x, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  · intro f _
    refine Integrable.mul_const ?_ _
    exact (integrable_mul_exp_of_le_norm_pow hb (by fun_prop) n (abs_prod_inner_le q f)).bdd_mul
      (measurable_signProd I q 0).aestronglyMeasurable (ae_of_all _ (norm_signProd_le_one I q 0))

theorem integral_signProd_mul_prod_inner_eq_zero (q : OrthonormalBasis (Fin d) ℝ (E d))
    {I : Finset (Fin d)} {f : Fin n → Fin d} {i : Fin d} (hi : i ∈ I) (hf : ∀ l, f l ≠ i) (b : ℝ) :
    ∫ x, signProd I q 0 x * ((∏ l, inner ℝ (q (f l)) x) * Real.exp (-b * ‖x‖ ^ 2)) = 0 := by
  refine integral_signProd_mul_eq_zero_of_reflection q hi fun x => ?_
  simp only [inner_reflection_basis, hf, ite_false, LinearIsometryEquiv.norm_map]

/-- The integral of the sign product of more than `n` coordinates against an `n`-form vanishes. -/
theorem integral_signProd_mul_multilinear_eq_zero_of_lt (q : OrthonormalBasis (Fin d) ℝ (E d))
    {I : Finset (Fin d)} (hI : n < I.card)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E d) ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ x, signProd I q 0 x * ((A fun _ => x) * Real.exp (-b * ‖x‖ ^ 2)) = 0 := by
  rw [integral_signProd_mul_multilinear_eq_sum q I A hb]
  refine Finset.sum_eq_zero fun f _ => ?_
  obtain ⟨i, hi, hif⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Finset.univ.image f) (t := I) ((Finset.card_image_le.trans (by simp)).trans_lt hI)
  rw [integral_signProd_mul_prod_inner_eq_zero q hi (fun l hl => hif (by simp [← hl])), zero_mul]

/-- The integral of the sign product over `I` against an `n`-form vanishes if `|I| + n` is odd. -/
theorem integral_signProd_mul_multilinear_eq_zero_of_odd (u : Fin d → E d) {I : Finset (Fin d)}
    (hI : Odd (I.card + n)) (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E d) ℝ) (b : ℝ) :
    ∫ x, signProd I u 0 x * ((A fun _ => x) * Real.exp (-b * ‖x‖ ^ 2)) = 0 := by
  refine integral_signProd_mul_eq_zero_of_odd u hI fun x => ?_
  have : (A fun _ => -x) = (-1) ^ n * A fun _ => x := by
    simpa using A.map_smul_univ (fun _ => (-1 : ℝ)) fun _ => x
  rw [this, norm_neg, mul_assoc]

/-- The constant of `integral_signProd_mul_multilinear` is positive. -/
theorem integral_prod_abs_inner_mul_exp_pos (q : OrthonormalBasis (Fin d) ℝ (E d))
    (f : Fin n → Fin d) {b : ℝ} (hb : 0 < b) :
    0 < ∫ x, (∏ l, |inner ℝ (q (f l)) x|) * Real.exp (-b * ‖x‖ ^ 2) := by
  refine integral_pos_of_integrable_nonneg_ne_zero (x := ∑ i, q i) (by fun_prop)
    (integrable_mul_exp_of_le_norm_pow hb (C := 1) (by fun_prop) n fun x => ?_)
    (fun x => by positivity) ?_
  · rw [← Finset.abs_prod, abs_abs]
    exact abs_prod_inner_le q f x
  · refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ => ?_) (Real.exp_ne_zero _)
    simp [inner_sum, q.inner_eq_ite]

/-- **Walsh coefficients of homogeneous polynomials.** If `f` is an injective family of `n`
indices with image `I`, then the integral of `∏_{i ∈ I} sign ⟪qᵢ, x⟫ · A(x, …, x)` against
`exp(-b‖x‖²)` is a positive constant times the coefficient `∑_σ A(q_{f(σ 0)}, …, q_{f(σ (n-1))})` of
`∏_{i ∈ I} ⟪qᵢ, x⟫` in the polynomial `A(x, …, x)` (arXiv:2608.23312, Section 2). -/
theorem integral_signProd_mul_multilinear (q : OrthonormalBasis (Fin d) ℝ (E d))
    {f : Fin n → Fin d} (hf : Function.Injective f)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E d) ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ x, signProd (Finset.univ.image f) q 0 x * ((A fun _ => x) * Real.exp (-b * ‖x‖ ^ 2)) =
      (∫ x, (∏ l, |inner ℝ (q (f l)) x|) * Real.exp (-b * ‖x‖ ^ 2)) *
        ∑ σ : Equiv.Perm (Fin n), A fun l => q (f (σ l)) := by
  rw [integral_signProd_mul_multilinear_eq_sum q _ A hb]
  have hinj : Function.Injective fun σ : Equiv.Perm (Fin n) => f ∘ σ := fun σ τ h =>
    Equiv.ext fun l => hf (congrFun h l)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun σ : Equiv.Perm (Fin n) =>
    f ∘ σ)), Finset.sum_image fun σ _ τ _ h => hinj h, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [signProd_zero_right, Finset.prod_image fun a _ c _ h => hf h, Function.comp_apply]
    rw [Equiv.prod_comp σ fun l => inner ℝ (q (f l)) x, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rcases lt_trichotomy (inner ℝ (q (f l)) x) 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h, neg_one_mul]
    · simp [h]
    · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
  · intro g _ hg
    by_cases hr : ∀ l, ∃ m, g m = f l
    · choose τ hτ using hr
      have hτi : Function.Injective τ := fun a c h => hf (by rw [← hτ a, h, hτ])
      let σ := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi)
      refine absurd (Finset.mem_image.mpr ⟨σ.symm, Finset.mem_univ _, ?_⟩) hg
      funext l
      rw [Function.comp_apply, ← hτ]
      exact congrArg g (σ.apply_symm_apply l)
    · push Not at hr
      obtain ⟨l, hl⟩ := hr
      rw [integral_signProd_mul_prod_inner_eq_zero q
        (Finset.mem_image_of_mem f (Finset.mem_univ l)) hl, zero_mul]

end TopComb.MassPartition
