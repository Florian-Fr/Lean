module

public import TopComb.MassPartition.FourHyperplanes.GaussianParity
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# First-order expansion of Gaussian integrals under affine perturbations

For a bounded measurable function `g` on a finite-dimensional real inner product space `V` the
integral `∫ g(w) exp(-‖w + Mw + β‖²/2) dw` is differentiable at `(M, β) = (0, 0)` as a function of
the linear map `M` and the vector `β`, with derivative
`(M, β) ↦ -∫ g(w) ⟪w, Mw + β⟫ exp(-‖w‖²/2) dw`. This is `hasFDerivAt_integral_mul_exp` with
`gaussianDeriv_apply`, for perturbations `w ↦ w + T(w) z` that are linear in a parameter `z`.

For `g = ∏_{i ∈ I} sign ⟪qᵢ, w⟫` with an orthonormal basis `q` the derivative `signDeriv q I`
* vanishes for `|I| ≥ 3` (`signDeriv_eq_zero`),
* is a negative multiple of `⟪qᵢ, β⟫` for `I = {i}` (`signDeriv_singleton`),
* is a negative multiple of `⟪qᵢ, M qⱼ⟫ + ⟪qⱼ, M qᵢ⟫` for `I = {i, j}` (`signDeriv_pair`).

So the coefficients with `|I| ≤ 2` determine a strictly triangular perturbation up to a constant
(`exists_norm_le_of_abs_signDeriv_le`). This is the description of the derivative of the Walsh
coefficients at an orthonormal frame in Section 2 of arXiv:2608.23312.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace TopComb.MassPartition

section General

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- The derivative of `z ↦ exp(-‖w + T z‖²/2)` for a continuous linear map `T`. -/
def expAffineDeriv (T : H →L[ℝ] V) (w : V) (z : H) : H →L[ℝ] ℝ :=
  (-Real.exp (-(1 / 2) * ‖w + T z‖ ^ 2)) • (innerSL ℝ (w + T z)).comp T

theorem hasFDerivAt_exp_affine (T : H →L[ℝ] V) (w : V) (z : H) :
    HasFDerivAt (fun z => Real.exp (-(1 / 2) * ‖w + T z‖ ^ 2)) (expAffineDeriv T w z) z := by
  have h := ((T.hasFDerivAt (x := z)).const_add w).norm_sq.const_mul (-(1 / 2 : ℝ))
  refine h.exp.congr_fderiv ?_
  ext y
  simp [expAffineDeriv]

theorem norm_expAffineDeriv_le {T : H →L[ℝ] V} {w : V} (hT : ‖T‖ ≤ ‖w‖ + 1) {z : H}
    (hz : ‖z‖ ≤ 1 / 4) :
    ‖expAffineDeriv T w z‖ ≤
      2 * Real.exp 1 * ((‖w‖ + 1) ^ 2 * Real.exp (-(3 / 16) * ‖w‖ ^ 2)) := by
  set v := w + T z with hv
  have h0 := norm_nonneg w
  have h1 : ‖T z‖ ≤ 1 / 4 * (‖w‖ + 1) :=
    calc ‖T z‖ ≤ (‖w‖ + 1) * (1 / 4) := T.le_of_opNorm_le_of_le hT hz
      _ = _ := mul_comm _ _
  have h2 : ‖v‖ ≤ 2 * (‖w‖ + 1) := by linarith [norm_add_le w (T z)]
  have h3 : ‖w‖ ≤ ‖v‖ + 1 / 4 * (‖w‖ + 1) := by
    have : w = v - T z := by rw [hv]; abel
    calc ‖w‖ = ‖v - T z‖ := by rw [← this]
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  have h4 : 3 / 8 * ‖w‖ ^ 2 - 1 / 8 ≤ ‖v‖ ^ 2 := by
    rcases le_total (1 / 3) ‖w‖ with h | h
    · nlinarith [sq_nonneg (‖w‖ - 1), norm_nonneg v]
    · nlinarith [norm_nonneg v, sq_nonneg ‖v‖]
  have h5 : Real.exp (-(1 / 2) * ‖v‖ ^ 2) ≤ Real.exp 1 * Real.exp (-(3 / 16) * ‖w‖ ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h6 : ‖(innerSL ℝ v).comp T‖ ≤ 2 * (‖w‖ + 1) * (‖w‖ + 1) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      rw [innerSL_apply_norm]
      gcongr
  rw [expAffineDeriv, norm_smul, norm_neg, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc Real.exp (-(1 / 2) * ‖v‖ ^ 2) * ‖(innerSL ℝ v).comp T‖
      ≤ (Real.exp 1 * Real.exp (-(3 / 16) * ‖w‖ ^ 2)) * (2 * (‖w‖ + 1) * (‖w‖ + 1)) := by
        gcongr
    _ = _ := by ring

theorem continuous_expAffineDeriv_zero {T : V → H →L[ℝ] V} (hT : Continuous T) :
    Continuous fun w : V => expAffineDeriv (T w) w (0 : H) := by
  simp only [expAffineDeriv, map_zero, add_zero]
  exact (by fun_prop : Continuous fun w : V => -Real.exp (-(1 / 2) * ‖w‖ ^ 2)).smul
    ((innerSL ℝ).continuous.clm_comp hT)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The derivative at zero of `z ↦ ∫ g(w) exp(-‖w + T(w) z‖²/2) dw`. -/
def gaussianDeriv (T : V → H →L[ℝ] V) (g : V → ℝ) : H →L[ℝ] ℝ :=
  ∫ w, g w • expAffineDeriv (T w) w 0

theorem integrable_sq_mul_exp : Integrable fun w : V =>
    2 * Real.exp 1 * ((‖w‖ + 1) ^ 2 * Real.exp (-(3 / 16) * ‖w‖ ^ 2)) := by
  refine Integrable.const_mul ?_ _
  have h := fun n => integrable_norm_pow_mul_exp (V := V) (b := 3 / 16) (by norm_num) n
  refine (((h 2).add ((h 1).const_mul 2)).add (h 0)).congr (ae_of_all _ fun w => ?_)
  simp only [Pi.add_apply]
  ring

theorem integrable_smul_expAffineDeriv {T : V → H →L[ℝ] V} (hT : Continuous T)
    (hT' : ∀ w, ‖T w‖ ≤ ‖w‖ + 1) {g : V → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ w, |g w| ≤ C) :
    Integrable fun w : V => g w • expAffineDeriv (T w) w (0 : H) := by
  refine (integrable_sq_mul_exp.const_mul C).mono'
    (hg.aestronglyMeasurable.smul (continuous_expAffineDeriv_zero hT).aestronglyMeasurable)
    (ae_of_all _ fun w => ?_)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC w)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hC w) (norm_expAffineDeriv_le (hT' w) (by simp)) (norm_nonneg _) hC0

/-- **First-order expansion of Gaussian integrals.** Let `g` be a bounded measurable function and
let `T(w)`, `w ∈ V`, be linear maps from a parameter space to `V` that depend continuously on `w`
and have norm at most `‖w‖ + 1`. Then the integral `∫ g(w) exp(-‖w + T(w) z‖²/2) dw` is
differentiable at `z = 0`. -/
theorem hasFDerivAt_integral_mul_exp {T : V → H →L[ℝ] V} (hT : Continuous T)
    (hT' : ∀ w, ‖T w‖ ≤ ‖w‖ + 1) {g : V → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ w, |g w| ≤ C) :
    HasFDerivAt (fun z : H => ∫ w, g w * Real.exp (-(1 / 2) * ‖w + T w z‖ ^ 2))
      (gaussianDeriv T g) 0 := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z w => g w * Real.exp (-(1 / 2) * ‖w + T w z‖ ^ 2))
    (F' := fun z w => g w • expAffineDeriv (T w) w z)
    (bound := fun w => C *
      (2 * Real.exp 1 * ((‖w‖ + 1) ^ 2 * Real.exp (-(3 / 16) * ‖w‖ ^ 2))))
    (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)) (.of_forall fun z => ?_) ?_ ?_
    (ae_of_all _ fun w z hz => ?_) (integrable_sq_mul_exp.const_mul C)
    (ae_of_all _ fun w z _ => ?_)
  · exact hg.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · simp only [map_zero, add_zero]
    exact (integrable_exp_neg_mul_norm_sq (by norm_num : (0 : ℝ) < 1 / 2)).bdd_mul
      hg.aestronglyMeasurable (ae_of_all _ hC)
  · exact (integrable_smul_expAffineDeriv hT hT' hg hC).aestronglyMeasurable
  · have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC w)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hC w) (norm_expAffineDeriv_le (hT' w) (mem_ball_zero_iff.mp hz).le)
      (norm_nonneg _) hC0
  · simpa only [smul_eq_mul] using (hasFDerivAt_exp_affine (T w) w z).const_mul (g w)

theorem gaussianDeriv_apply {T : V → H →L[ℝ] V} (hT : Continuous T)
    (hT' : ∀ w, ‖T w‖ ≤ ‖w‖ + 1) {g : V → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ w, |g w| ≤ C)
    (z : H) :
    gaussianDeriv T g z =
      -∫ w, g w * (inner ℝ w (T w z) * Real.exp (-(1 / 2) * ‖w‖ ^ 2)) := by
  rw [gaussianDeriv, ContinuousLinearMap.integral_apply
    (integrable_smul_expAffineDeriv hT hT' hg hC), ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [expAffineDeriv, map_zero, add_zero, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul]
  ring

omit [InnerProductSpace ℝ V] [NormedAddCommGroup V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] in
/-- Finitely many linear forms without a common zero on `W ∖ {0}` bound the norm on `W`. -/
theorem exists_norm_le_of_forall_abs_le [FiniteDimensional ℝ H] {ι : Type*} [Fintype ι]
    (W : Submodule ℝ H) (L : ι → H →L[ℝ] ℝ) (h : ∀ z ∈ W, (∀ i, L i z = 0) → z = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ W, ∀ δ : ℝ, 0 ≤ δ → (∀ i, |L i z| ≤ δ) → ‖z‖ ≤ K * δ := by
  let Ψ : W →ₗ[ℝ] (ι → ℝ) := (LinearMap.pi fun i => (L i : H →ₗ[ℝ] ℝ)).comp W.subtype
  have hker : LinearMap.ker Ψ = ⊥ := (Submodule.eq_bot_iff _).mpr fun z hz =>
    Subtype.ext (h z z.2 fun i => congrFun (LinearMap.mem_ker.mp hz) i)
  obtain ⟨K, hK, hanti⟩ := Ψ.exists_antilipschitzWith hker
  refine ⟨K, hK, fun z hz δ hδ h => ?_⟩
  exact (ZeroHomClass.bound_of_antilipschitz Ψ hanti ⟨z, hz⟩).trans
    (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hδ).mpr fun i => h i) K.2)

/-- The linear map `(M, β) ↦ Mw + β`. -/
def affineEval (w : V) : ((V →L[ℝ] V) × V) →L[ℝ] V :=
  (ContinuousLinearMap.apply ℝ V w).comp (ContinuousLinearMap.fst ℝ (V →L[ℝ] V) V) +
    ContinuousLinearMap.snd ℝ (V →L[ℝ] V) V

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem affineEval_apply (w : V) (z : (V →L[ℝ] V) × V) :
    affineEval w z = z.1 w + z.2 := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_affineEval : Continuous (affineEval : V → ((V →L[ℝ] V) × V) →L[ℝ] V) := by
  unfold affineEval
  fun_prop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_affineEval_le (w : V) : ‖affineEval w‖ ≤ ‖w‖ + 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [affineEval_apply]
  have h1 : ‖z.1 w‖ ≤ ‖z‖ * ‖w‖ :=
    (z.1.le_opNorm w).trans (by gcongr; exact norm_fst_le z)
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  linarith [norm_add_le (z.1 w) z.2]

end General

/-! ### Sign products -/

variable {d : ℕ}

/-- The linear form `x ↦ ⟪x, β⟫` as a one-linear form. -/
def innerForm (β : E d) : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E d) ℝ where
  toFun v := inner ℝ (v 0) β
  map_update_add' v i x y := by
    obtain rfl := Subsingleton.elim i 0
    simp [inner_add_left]
  map_update_smul' v i c x := by
    obtain rfl := Subsingleton.elim i 0
    simp [real_inner_smul_left]
  cont := by fun_prop

/-- The bilinear form `(x, y) ↦ ⟪x, My⟫` as a two-linear form. -/
def opForm (M : E d →L[ℝ] E d) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E d) ℝ where
  toFun v := inner ℝ (v 0) (M (v 1))
  map_update_add' v i x y := by
    fin_cases i <;> simp [inner_add_left, inner_add_right]
  map_update_smul' v i c x := by
    fin_cases i <;> simp [real_inner_smul_left, real_inner_smul_right]
  cont := by fun_prop

@[simp] theorem innerForm_apply (β : E d) (v : Fin 1 → E d) :
    innerForm β v = inner ℝ (v 0) β := rfl

@[simp] theorem opForm_apply (M : E d →L[ℝ] E d) (v : Fin 2 → E d) :
    opForm M v = inner ℝ (v 0) (M (v 1)) := rfl

/-- The derivative at zero of `(M, β) ↦ ∫ ∏_{i ∈ I} sign ⟪qᵢ, w⟫ exp(-‖w + Mw + β‖²/2) dw`. -/
def signDeriv (q : OrthonormalBasis (Fin d) ℝ (E d)) (I : Finset (Fin d)) :
    ((E d →L[ℝ] E d) × E d) →L[ℝ] ℝ :=
  gaussianDeriv affineEval (signProd I q 0)

theorem integrable_signProd_mul_multilinear {k n : ℕ} (u : Fin k → E d) (I : Finset (Fin k))
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E d) ℝ) {b : ℝ} (hb : 0 < b) :
    Integrable fun x => signProd I u 0 x * ((A fun _ => x) * Real.exp (-b * ‖x‖ ^ 2)) :=
  (integrable_mul_exp_of_le_norm_pow hb (continuous_multilinear_diag A).measurable n
    (abs_multilinear_diag_le A)).bdd_mul (measurable_signProd I u 0).aestronglyMeasurable
      (ae_of_all _ (norm_signProd_le_one I u 0))

theorem signDeriv_apply (q : OrthonormalBasis (Fin d) ℝ (E d)) (I : Finset (Fin d))
    (z : (E d →L[ℝ] E d) × E d) :
    signDeriv q I z =
      -((∫ w, signProd I q 0 w * ((opForm z.1 fun _ => w) * Real.exp (-(1 / 2) * ‖w‖ ^ 2))) +
        ∫ w, signProd I q 0 w * ((innerForm z.2 fun _ => w) * Real.exp (-(1 / 2) * ‖w‖ ^ 2))) := by
  have h := gaussianDeriv_apply (H := (E d →L[ℝ] E d) × E d) (T := affineEval)
    continuous_affineEval norm_affineEval_le (measurable_signProd I q 0)
    (abs_signProd_le_one I q 0) z
  refine h.trans ?_
  rw [← integral_add (integrable_signProd_mul_multilinear _ _ _ (by norm_num))
      (integrable_signProd_mul_multilinear _ _ _ (by norm_num))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [opForm_apply, innerForm_apply, affineEval_apply, inner_add_right]
  ring

/-- For at least three hyperplanes the first-order term vanishes. -/
theorem signDeriv_eq_zero (q : OrthonormalBasis (Fin d) ℝ (E d)) {I : Finset (Fin d)}
    (hI : 3 ≤ I.card) : signDeriv q I = 0 := by
  refine ContinuousLinearMap.ext fun z => ?_
  rw [signDeriv_apply, integral_signProd_mul_multilinear_eq_zero_of_lt q (by omega) _ (by norm_num),
    integral_signProd_mul_multilinear_eq_zero_of_lt q (by omega) _ (by norm_num)]
  simp

/-- The first-order term for one hyperplane is a negative multiple of its offset. -/
theorem signDeriv_singleton (q : OrthonormalBasis (Fin d) ℝ (E d)) (i : Fin d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z, signDeriv q {i} z = -κ * inner ℝ (q i) z.2 := by
  refine ⟨_, integral_prod_abs_inner_mul_exp_pos q (fun _ : Fin 1 => i)
    (by norm_num : (0 : ℝ) < 1 / 2), fun z => ?_⟩
  have h := integral_signProd_mul_multilinear q (f := fun _ : Fin 1 => i)
    (Function.injective_of_subsingleton _) (innerForm z.2) (by norm_num : (0 : ℝ) < 1 / 2)
  have hI : Finset.univ.image (fun _ : Fin 1 => i) = {i} := by simp
  rw [hI] at h
  rw [signDeriv_apply, integral_signProd_mul_multilinear_eq_zero_of_odd _ (by simp; decide) _ _, h]
  simp

/-- The first-order term for two hyperplanes is a negative multiple of the symmetrized matrix
entry. -/
theorem signDeriv_pair (q : OrthonormalBasis (Fin d) ℝ (E d)) {i j : Fin d} (hij : i ≠ j) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z, signDeriv q {i, j} z =
      -κ * (inner ℝ (q i) (z.1 (q j)) + inner ℝ (q j) (z.1 (q i))) := by
  refine ⟨_, integral_prod_abs_inner_mul_exp_pos q ![i, j]
    (by norm_num : (0 : ℝ) < 1 / 2), fun z => ?_⟩
  have hinj : Function.Injective ![i, j] := by
    intro a c h
    fin_cases a <;> fin_cases c <;> simp_all
  have h := integral_signProd_mul_multilinear q hinj (opForm z.1) (by norm_num : (0 : ℝ) < 1 / 2)
  have hI : Finset.univ.image ![i, j] = {i, j} := by
    ext l; simp [Fin.exists_fin_two, eq_comm]
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hI, hperm, Finset.sum_pair (by decide)] at h
  rw [signDeriv_apply, integral_signProd_mul_multilinear_eq_zero_of_lt q (by
    rw [Finset.card_pair hij]; norm_num) (innerForm z.2) (by norm_num), h]
  simp

theorem ext_inner_basis (q : OrthonormalBasis (Fin d) ℝ (E d)) {x y : E d}
    (h : ∀ i, inner ℝ (q i) x = inner ℝ (q i) y) : x = y := by
  rw [← q.sum_repr' x, ← q.sum_repr' y]
  simp only [h]

/-- The perturbations `(M, β)` for which the matrix of `M` in the basis `q` is strictly lower
triangular. -/
def strictLower (q : OrthonormalBasis (Fin d) ℝ (E d)) :
    Submodule ℝ ((E d →L[ℝ] E d) × E d) where
  carrier := {z | ∀ i j, i ≤ j → inner ℝ (q i) (z.1 (q j)) = 0}
  add_mem' hx hy i j hij := by simp [inner_add_right, hx i j hij, hy i j hij]
  zero_mem' i j _ := by simp
  smul_mem' c x hx i j hij := by simp [real_inner_smul_right, hx i j hij]

/-- The first-order terms for one and two hyperplanes bound a strictly triangular perturbation. -/
theorem exists_norm_le_of_abs_signDeriv_le (q : OrthonormalBasis (Fin d) ℝ (E d)) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ strictLower q, ∀ δ : ℝ, 0 ≤ δ →
      (∀ I : Finset (Fin d), I.Nonempty → I.card ≤ 2 → |signDeriv q I z| ≤ δ) → ‖z‖ ≤ K * δ := by
  obtain ⟨K, hK, h⟩ := exists_norm_le_of_forall_abs_le (H := (E d →L[ℝ] E d) × E d)
    (ι := {I : Finset (Fin d) // I.Nonempty ∧ I.card ≤ 2}) (strictLower q)
    (fun I => signDeriv q I) fun z hz hz0 => by
    have h2 : z.2 = 0 := by
      refine ext_inner_basis q fun i => ?_
      obtain ⟨κ, hκ, h⟩ := signDeriv_singleton q i
      have := hz0 ⟨{i}, by simp⟩
      rw [h] at this
      simpa [hκ.ne'] using this
    have hlow : ∀ i j, j < i → inner ℝ (q i) (z.1 (q j)) = 0 := by
      intro i j hij
      obtain ⟨κ, hκ, h⟩ := signDeriv_pair q hij.ne'
      have := hz0 ⟨{i, j}, by simp, Finset.card_le_two⟩
      rw [h, hz j i hij.le] at this
      simpa [hκ.ne'] using this
    have h1 : z.1 = 0 := by
      refine ContinuousLinearMap.coe_injective (q.toBasis.ext fun j => ?_)
      refine ext_inner_basis q fun i => ?_
      rcases le_or_gt i j with hij | hij
      · simpa using hz i j hij
      · simpa using hlow i j hij
    exact Prod.ext h1 h2
  exact ⟨K, hK, fun z hz δ hδ h' => h z hz δ hδ fun I => h' I I.2.1 I.2.2⟩

end TopComb.MassPartition
