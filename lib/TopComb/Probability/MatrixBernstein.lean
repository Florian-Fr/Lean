module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import TopComb.LinAlg.LiebTrace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Bernstein's inequality for sums of independent random matrices

Let `X i` be finitely many independent random symmetric `n × n` matrices with mean zero and
`‖X i‖ ≤ M`, and let `v > 0` be a bound for the operator norm of `∑ i, E (X i) ^ 2`. Then for
`a > 0` `P (a ≤ ‖∑ i, X i‖) ≤ 2 n exp (- a ^ 2 / (2 v + 2 M a / 3))` (`TopComb.matrix_bernstein`),
and similarly for the deviation from the mean (`TopComb.matrix_bernstein_sub_mean`). The norm is the
operator norm on Euclidean space.

References: J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Found. Comput.
Math. 12 (2012), 389–434; F. Chung and M. Radcliffe, *On the spectra of general random graphs*,
Electron. J. Combin. 18 (2011), no. 1, Paper 215.
-/

open Matrix NormedSpace MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace TopComb

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Symmetric matrices and their eigenvalues -/

private theorem norm_orthogonal_le {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) : ‖U‖ ≤ 1 := by
  have h1 : ‖U‖ * ‖U‖ = ‖(1 : Matrix n n ℝ)‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial, hU]
  have h2 : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
  nlinarith [norm_nonneg U]

theorem l2_opNorm_orthogonal_diagonal {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (a : n → ℝ) : ‖U * diagonal a * Uᵀ‖ = ‖a‖ := by
  have h1 := norm_orthogonal_le hU
  have h2 : ‖Uᵀ‖ ≤ 1 := norm_orthogonal_le (by rw [transpose_transpose, hU'])
  have h3 : ∀ B V W : Matrix n n ℝ, ‖V‖ ≤ 1 → ‖W‖ ≤ 1 → ‖V * B * W‖ ≤ ‖B‖ := fun B V W hV hW =>
    calc ‖V * B * W‖ ≤ ‖V * B‖ * ‖W‖ := norm_mul_le _ _
      _ ≤ ‖V * B‖ * 1 := by gcongr
      _ ≤ ‖V‖ * ‖B‖ * 1 := by
          gcongr
          exact norm_mul_le _ _
      _ ≤ 1 * ‖B‖ * 1 := by gcongr
      _ = ‖B‖ := by ring
  refine le_antisymm ((h3 _ _ _ h1 h2).trans_eq (l2_opNorm_diagonal a)) ?_
  have h4 : diagonal a = Uᵀ * (U * diagonal a * Uᵀ) * U := by
    calc diagonal a = (Uᵀ * U) * diagonal a * (Uᵀ * U) := by rw [hU, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  rw [← l2_opNorm_diagonal a]
  conv_lhs => rw [h4]
  exact h3 _ _ _ h2 h1

private theorem posSemidef_orthogonal_diagonal (U : Matrix n n ℝ) {a : n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (U * diagonal a * Uᵀ).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_diagonal_iff.2 ha).mul_mul_conjTranspose_same U

/-- `‖A‖ - A` is positive semidefinite for symmetric `A`. -/
theorem posSemidef_smul_one_sub {A : Matrix n n ℝ} (hA : Aᵀ = A) {c : ℝ} (hc : ‖A‖ ≤ c) :
    (c • (1 : Matrix n n ℝ) - A).PosSemidef := by
  obtain ⟨U, a, hU, hU', hAU⟩ := exists_orthogonal_diagonal hA
  have h1 : c • (1 : Matrix n n ℝ) - A = U * diagonal (fun i => c - a i) * Uᵀ := by
    have : diagonal (fun i => c - a i) = c • (1 : Matrix n n ℝ) - diagonal a := by
      rw [smul_one_eq_diagonal, diagonal_sub]
    rw [this, mul_sub, sub_mul, ← hAU, mul_smul_comm, mul_one, smul_mul_assoc, hU']
  rw [h1]
  refine posSemidef_orthogonal_diagonal U fun i => sub_nonneg.2 ?_
  rw [hAU, l2_opNorm_orthogonal_diagonal hU hU'] at hc
  exact (le_abs_self _).trans ((norm_le_pi_norm a i).trans hc)

/-- `tr e^A ≤ n e^c` for a symmetric matrix `A` with `‖A‖ ≤ c`. -/
theorem trace_exp_le_card_mul_exp {A : Matrix n n ℝ} (hA : Aᵀ = A) {c : ℝ} (hc : ‖A‖ ≤ c) :
    trace (exp A) ≤ Fintype.card n * Real.exp c := by
  refine (trace_exp_le_trace_exp hA (by simp) (posSemidef_smul_one_sub hA hc)).trans_eq ?_
  have h := exp_orthogonal_diagonal (U := (1 : Matrix n n ℝ)) (by simp) fun _ => c
  simp only [transpose_one, one_mul, mul_one] at h
  rw [smul_one_eq_diagonal, h]
  simp

/-- `e^K - 1 - K` is positive semidefinite for symmetric `K`. -/
theorem posSemidef_exp_sub_one_sub {K : Matrix n n ℝ} (hK : Kᵀ = K) :
    (exp K - 1 - K).PosSemidef := by
  obtain ⟨U, k, hU, hU', rfl⟩ := exists_orthogonal_diagonal hK
  have h1 : exp (U * diagonal k * Uᵀ) - 1 - U * diagonal k * Uᵀ =
      U * diagonal (fun i => Real.exp (k i) - 1 - k i) * Uᵀ := by
    have : diagonal (fun i => Real.exp (k i) - 1 - k i) =
        diagonal (fun i => Real.exp (k i)) - 1 - diagonal k := by
      rw [← diagonal_one, diagonal_sub, diagonal_sub]
    rw [exp_orthogonal_diagonal hU, this, mul_sub, mul_sub, sub_mul, sub_mul, mul_one, hU']
  rw [h1]
  exact posSemidef_orthogonal_diagonal U fun i => by linarith [Real.add_one_le_exp (k i)]

/-- `e^y ≤ 1 + y + y² / (2 (1 - c / 3))` for real numbers `y ≤ c < 3`. -/
theorem exp_le_one_add_add_sq_div {y c : ℝ} (hy : y ≤ c) (hc : c < 3) :
    Real.exp y ≤ 1 + y + y ^ 2 / (2 * (1 - c / 3)) := by
  -- the function `3 + 2 y + y² / 2 - (3 - y) e^y` and its derivative
  have d1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => 2 + y - (2 - y) * Real.exp y)
      (1 - (1 - x) * Real.exp x) x := fun x => by
    refine (((hasDerivAt_id' x).const_add 2).sub (((hasDerivAt_id' x).const_sub 2).mul
      (Real.hasDerivAt_exp x))).congr_deriv ?_
    ring
  have d2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => 3 + 2 * y + y ^ 2 / 2 - (3 - y) * Real.exp y)
      (2 + x - (2 - x) * Real.exp x) x := fun x => by
    refine ((((hasDerivAt_id' x).const_mul 2).const_add 3).add
      ((hasDerivAt_pow 2 x).div_const 2) |>.sub (((hasDerivAt_id' x).const_sub 3).mul
      (Real.hasDerivAt_exp x))).congr_deriv ?_
    simp
    ring
  have m1 : Monotone fun y : ℝ => 2 + y - (2 - y) * Real.exp y :=
    monotone_of_hasDerivAt_nonneg d1 fun x => by
      have h1 := Real.add_one_le_exp (-x)
      have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
      simp only [Pi.zero_apply]
      nlinarith [Real.exp_pos x]
  have h0 : 0 ≤ 3 + 2 * y + y ^ 2 / 2 - (3 - y) * Real.exp y := by
    have e0 : (3 : ℝ) + 2 * 0 + 0 ^ 2 / 2 - (3 - 0) * Real.exp 0 = 0 := by simp
    rcases le_total 0 y with h | h
    · have := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
        (fun x _ => (d2 x).continuousAt.continuousWithinAt)
        (fun x _ => (d2 x).differentiableAt.differentiableWithinAt) (fun x hx => by
          rw [interior_Ici] at hx
          rw [(d2 x).deriv]
          have := m1 (le_of_lt hx)
          simpa using this) Set.self_mem_Ici h h
      simp only at this
      linarith
    · have := antitoneOn_of_deriv_nonpos (convex_Iic (0 : ℝ))
        (fun x _ => (d2 x).continuousAt.continuousWithinAt)
        (fun x _ => (d2 x).differentiableAt.differentiableWithinAt) (fun x hx => by
          rw [interior_Iic] at hx
          rw [(d2 x).deriv]
          have := m1 (le_of_lt hx)
          simpa using this) h Set.self_mem_Iic h
      simp only at this
      linarith
  have h3 : 0 < 3 - y := by linarith
  have h4 : Real.exp y ≤ 1 + y + y ^ 2 / (2 * (1 - y / 3)) := by
    have : 1 + y + y ^ 2 / (2 * (1 - y / 3)) = (3 + 2 * y + y ^ 2 / 2) / (3 - y) := by
      have : 1 - y / 3 = (3 - y) / 3 := by ring
      rw [this]
      field_simp
      ring
    rw [this, le_div_iff₀ h3]
    linarith
  refine h4.trans ?_
  have h5 : 0 < 1 - c / 3 := by linarith
  gcongr

/-- `1 + θ A + g A² - e^(θ A)` is positive semidefinite for a symmetric matrix `A` with `‖A‖ ≤ M`,
where `g = θ² / (2 (1 - θ M / 3))` and `0 ≤ θ`, `θ M < 3`. -/
theorem posSemidef_one_add_sub_exp {A : Matrix n n ℝ} (hA : Aᵀ = A) {M θ : ℝ} (hM : ‖A‖ ≤ M)
    (hθ : 0 ≤ θ) (hθM : θ * M < 3) :
    (1 + θ • A + (θ ^ 2 / (2 * (1 - θ * M / 3))) • (A * A) - exp (θ • A)).PosSemidef := by
  obtain ⟨U, a, hU, hU', rfl⟩ := exists_orthogonal_diagonal hA
  set g := θ ^ 2 / (2 * (1 - θ * M / 3)) with hg
  have h1 : θ • (U * diagonal a * Uᵀ) = U * diagonal (fun i => θ * a i) * Uᵀ := by
    have : diagonal (fun i => θ * a i) = θ • diagonal a := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [this, mul_smul_comm, smul_mul_assoc]
  have h2 : U * diagonal a * Uᵀ * (U * diagonal a * Uᵀ) =
      U * diagonal (fun i => a i * a i) * Uᵀ := by
    rw [← diagonal_mul_diagonal]
    calc _ = U * diagonal a * (Uᵀ * U) * diagonal a * Uᵀ := by simp only [mul_assoc]
      _ = _ := by
          rw [hU, mul_one]
          simp only [mul_assoc]
  have h3 : 1 + θ • (U * diagonal a * Uᵀ) + g • (U * diagonal a * Uᵀ * (U * diagonal a * Uᵀ)) -
      exp (θ • (U * diagonal a * Uᵀ)) =
      U * diagonal (fun i => 1 + θ * a i + g * (a i * a i) - Real.exp (θ * a i)) * Uᵀ := by
    have : diagonal (fun i => 1 + θ * a i + g * (a i * a i) - Real.exp (θ * a i)) =
        1 + diagonal (fun i => θ * a i) + g • diagonal (fun i => a i * a i) -
          diagonal (fun i => Real.exp (θ * a i)) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [h2, h1, exp_orthogonal_diagonal hU, this, mul_sub, mul_add, mul_add, sub_mul, add_mul,
      add_mul, mul_one, hU', mul_smul_comm, smul_mul_assoc]
  rw [h3]
  refine posSemidef_orthogonal_diagonal U fun i => sub_nonneg.2 ?_
  rw [l2_opNorm_orthogonal_diagonal hU hU'] at hM
  have h4 : a i ≤ M := (le_abs_self _).trans ((norm_le_pi_norm a i).trans hM)
  refine (exp_le_one_add_add_sq_div (mul_le_mul_of_nonneg_left h4 hθ) hθM).trans_eq ?_
  rw [hg]
  ring

/-- A symmetric matrix `A` with `‖A‖ ≥ a > 0` has an eigenvalue of absolute value at least `a`, so
that `e^(θ a) ≤ tr e^(θ A) + tr e^(-θ A)` for `θ ≥ 0`. -/
theorem exp_le_trace_exp_add_trace_exp {A : Matrix n n ℝ} (hA : Aᵀ = A) {a θ : ℝ} (ha : 0 < a)
    (hθ : 0 ≤ θ) (h : a ≤ ‖A‖) :
    Real.exp (θ * a) ≤ trace (exp (θ • A)) + trace (exp (θ • -A)) := by
  obtain ⟨U, l, hU, hU', rfl⟩ := exists_orthogonal_diagonal hA
  rw [l2_opNorm_orthogonal_diagonal hU hU'] at h
  have h1 : ∀ t : ℝ, trace (exp (t • (U * diagonal l * Uᵀ))) = ∑ i, Real.exp (t * l i) := by
    intro t
    have : t • (U * diagonal l * Uᵀ) = U * diagonal (fun i => t * l i) * Uᵀ := by
      have : diagonal (fun i => t * l i) = t • diagonal l := by
        ext i j
        by_cases h : i = j <;> simp [h]
      rw [this, mul_smul_comm, smul_mul_assoc]
    rw [this, exp_orthogonal_diagonal hU, trace_mul_comm, ← mul_assoc, hU, one_mul, trace_diagonal]
  rw [smul_neg, ← neg_smul, h1, h1]
  obtain ⟨i, hi⟩ : ∃ i, a ≤ |l i| := by
    by_contra! hlt
    exact absurd h (not_le.2 ((pi_norm_lt_iff ha).2 hlt))
  have h2 : ∀ t : ℝ, Real.exp (t * l i) ≤ ∑ i, Real.exp (t * l i) := fun t =>
    Finset.single_le_sum (f := fun i => Real.exp (t * l i)) (fun _ _ => (Real.exp_pos _).le)
      (Finset.mem_univ i)
  have h3 : ∀ t : ℝ, 0 ≤ ∑ i, Real.exp (t * l i) := fun t =>
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  rcases le_abs.1 hi with h4 | h4
  · have : Real.exp (θ * a) ≤ Real.exp (θ * l i) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h4 hθ)
    linarith [h2 θ, h3 (-θ)]
  · have : Real.exp (θ * a) ≤ Real.exp (-θ * l i) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith [h2 (-θ), h3 θ]

/-! ### Sums of independent random matrices -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem continuous_exp_matrix : Continuous (exp : Matrix n n ℝ → Matrix n n ℝ) :=
  let : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix n n ℝ)
  exp_continuous

/-- A continuous function of a bounded random matrix is integrable. -/
theorem integrable_of_continuous_of_bounded {X : Ω → Matrix n n ℝ}
    (hX : Measurable X) {B : ℝ} (hB : ∀ ω, ‖X ω‖ ≤ B) {f : Matrix n n ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun ω => f (X ω)) μ := by
  have : ProperSpace (Matrix n n ℝ) := FiniteDimensional.proper ℝ _
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Matrix n n ℝ) B).exists_bound_of_continuousOn
    hf.continuousOn
  exact .of_bound (hf.measurable.comp hX).aestronglyMeasurable C (.of_forall fun ω =>
    hC _ (mem_closedBall_zero_iff.2 (hB ω)))

private theorem continuous_entry_exp (H : Matrix n n ℝ) (i j : n) :
    Continuous fun Y : Matrix n n ℝ => exp (H + Y) i j :=
  (continuous_exp_matrix.comp (continuous_const.add continuous_id)).matrix_elem i j

private theorem continuous_trace_exp (H : Matrix n n ℝ) :
    Continuous fun Y : Matrix n n ℝ => trace (exp (H + Y)) :=
  (continuous_exp_matrix.comp (continuous_const.add continuous_id)).matrix_trace

/-- The mean of `X²` for a random matrix `X`. -/
noncomputable def meanSq (μ : Measure Ω) (X : Ω → Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => ∫ ω, (X ω * X ω) i j ∂μ

omit [DecidableEq n] [IsProbabilityMeasure μ] in
theorem transpose_meanSq {X : Ω → Matrix n n ℝ} (hXt : ∀ ω, (X ω)ᵀ = X ω) :
    (meanSq μ X)ᵀ = meanSq μ X := by
  ext i j
  simp only [meanSq, transpose_apply, of_apply]
  congr 1
  funext ω
  rw [← transpose_apply (X ω * X ω), transpose_mul, hXt]

/-- One summand: `E tr exp (H + θ X) ≤ tr exp (H + g E X²)` for a random symmetric matrix `X` with
mean zero and `‖X‖ ≤ M`, where `g = θ² / (2 (1 - θ M / 3))` and `0 ≤ θ`, `θ M < 3`. -/
theorem integral_trace_exp_add_smul_le {X : Ω → Matrix n n ℝ} (hX : Measurable X)
    (hXt : ∀ ω, (X ω)ᵀ = X ω) {M : ℝ} (hM : ∀ ω, ‖X ω‖ ≤ M) (h0 : ∀ i j, ∫ ω, X ω i j ∂μ = 0)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθM : θ * M < 3) {H : Matrix n n ℝ} (hH : Hᵀ = H) :
    ∫ ω, trace (exp (H + θ • X ω)) ∂μ ≤
      trace (exp (H + (θ ^ 2 / (2 * (1 - θ * M / 3))) • meanSq μ X)) := by
  set g := θ ^ 2 / (2 * (1 - θ * M / 3))
  have hXt' : ∀ ω, (θ • X ω)ᵀ = θ • X ω := fun ω => by rw [transpose_smul, hXt]
  have hi : ∀ (H : Matrix n n ℝ) i j, Integrable (fun ω => exp (H + θ • X ω) i j) μ :=
    fun H i j => integrable_of_continuous_of_bounded hX hM
      ((continuous_entry_exp H i j).comp (continuous_const_smul θ))
  have hi0 : ∀ i j, Integrable (fun ω => exp (θ • X ω) i j) μ := fun i j => by
    simpa only [zero_add] using hi 0 i j
  obtain ⟨K, hKt, hK⟩ := exists_exp_eq_integral hXt' hi0
  refine (integral_trace_exp_add_le hXt' hi0 hH (hi H) hKt hK).trans ?_
  have hSt := transpose_meanSq (μ := μ) hXt
  refine trace_exp_le_trace_exp (by rw [transpose_add, hH, hKt])
    (by rw [transpose_add, hH, transpose_smul, hSt]) ?_
  have h1 : H + g • meanSq μ X - (H + K) =
      (exp K - 1 - K) + (1 + g • meanSq μ X - exp K) := by abel
  rw [h1]
  refine (posSemidef_exp_sub_one_sub hKt).add ?_
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_add,
      transpose_one, transpose_smul, hSt, transpose_exp_of_symm hKt]
  · let f : Matrix n n ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun Y => star v ⬝ᵥ (Y *ᵥ v)
        map_add' := fun Y Z => by rw [add_mulVec, dotProduct_add]
        map_smul' := fun c Y => by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply] }
    have j1 : ∀ i j, Integrable (fun ω => X ω i j) μ := fun i j =>
      integrable_of_continuous_of_bounded hX hM (f := fun Y => Y i j)
        (continuous_id.matrix_elem i j)
    have j2 : ∀ i j, Integrable (fun ω => (X ω * X ω) i j) μ := fun i j =>
      integrable_of_continuous_of_bounded hX hM (f := fun Y => (Y * Y) i j)
        ((continuous_id.matrix_mul continuous_id).matrix_elem i j)
    obtain ⟨i1, e1⟩ := integral_linearMap_matrix j1 f
    obtain ⟨i2, e2⟩ := integral_linearMap_matrix j2 f
    obtain ⟨i3, e3⟩ := integral_linearMap_matrix hi0 f
    rw [← hK] at e3
    have e1' : ∫ ω, f (X ω) ∂μ = 0 := by
      rw [e1, ← map_zero f]
      congr 1
      ext i j
      exact h0 i j
    have h2 : ∀ ω, 0 ≤ f 1 + θ * f (X ω) + g * f (X ω * X ω) - f (exp (θ • X ω)) := fun ω => by
      have := (posSemidef_one_add_sub_exp (hXt ω) (hM ω) hθ hθM).dotProduct_mulVec_nonneg v
      change 0 ≤ f _ at this
      rwa [map_sub, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    have h3 := integral_nonneg_of_ae (μ := μ) (.of_forall h2)
    have k1 : Integrable (fun ω => f 1 + θ * f (X ω)) μ := (integrable_const _).add (i1.const_mul θ)
    have k2 : Integrable (fun ω => f 1 + θ * f (X ω) + g * f (X ω * X ω)) μ :=
      k1.add (i2.const_mul g)
    rw [integral_sub k2 i3, integral_add k1 (i2.const_mul g),
      integral_add (integrable_const _) (i1.const_mul θ), integral_const_mul, integral_const_mul,
      e1', e2, e3] at h3
    change 0 ≤ f _
    rw [map_sub, map_add, map_smul, smul_eq_mul]
    simpa [meanSq] using h3

/-- The mean of `tr exp (H + θ ∑ i ∈ s, X i)` for independent random symmetric matrices `X i` with
mean zero and `‖X i‖ ≤ M`. -/
theorem integral_trace_exp_sum_le {ι : Type*} [DecidableEq ι] {X : ι → Ω → Matrix n n ℝ}
    (hX : ∀ i, Measurable (X i)) (hXt : ∀ i ω, (X i ω)ᵀ = X i ω) (hind : iIndepFun X μ) {M : ℝ}
    (hM : ∀ i ω, ‖X i ω‖ ≤ M) (h0 : ∀ k i j, ∫ ω, X k ω i j ∂μ = 0) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθM : θ * M < 3) (s : Finset ι) :
    ∀ {H : Matrix n n ℝ}, Hᵀ = H → ∫ ω, trace (exp (H + θ • ∑ i ∈ s, X i ω)) ∂μ ≤
      trace (exp (H + (θ ^ 2 / (2 * (1 - θ * M / 3))) • ∑ i ∈ s, meanSq μ (X i))) := by
  set g := θ ^ 2 / (2 * (1 - θ * M / 3))
  induction s using Finset.induction_on with
  | empty => intro H _; simp
  | insert k s hk ih =>
    intro H hH
    let S : Ω → Matrix n n ℝ := fun ω => ∑ i ∈ s, X i ω
    have hS : Measurable S := by
      have := Finset.measurable_fun_sum s fun i _ => hX i
      exact this
    have hSM : ∀ ω, ‖S ω‖ ≤ ∑ _i ∈ s, M := fun ω => norm_sum_le_of_le _ fun i _ => hM i ω
    have hSt : ∀ ω, (S ω)ᵀ = S ω := fun ω => by
      simp only [S, transpose_sum, hXt]
    have hindS : S ⟂ᵢ[μ] X k := by
      have := hind.indepFun_finsetSum_of_notMem hX hk
      convert this using 1
      ext ω : 1
      simp [S]
    have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable (hX k).aemeasurable).1 hindS
    let F : Matrix n n ℝ × Matrix n n ℝ → ℝ := fun p => trace (exp (H + θ • p.1 + θ • p.2))
    have hF : Continuous F := by
      refine (continuous_exp_matrix.comp ?_).matrix_trace
      fun_prop
    have : IsProbabilityMeasure (μ.map S) :=
      (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (μ.map (X k)) :=
      (Measure.isProbabilityMeasure_map_iff (hX k).aemeasurable).2 inferInstance
    have hpair : Measurable fun ω => (S ω, X k ω) := hS.prodMk (hX k)
    have hFi : Integrable F ((μ.map S).prod (μ.map (X k))) := by
      rw [← hlaw, integrable_map_measure hF.measurable.aestronglyMeasurable hpair.aemeasurable]
      have : ProperSpace (Matrix n n ℝ × Matrix n n ℝ) := FiniteDimensional.proper ℝ _
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Matrix n n ℝ × Matrix n n ℝ)
        (max (∑ _i ∈ s, M) M)).exists_bound_of_continuousOn hF.continuousOn
      exact .of_bound (hF.measurable.comp hpair).aestronglyMeasurable C (.of_forall fun ω =>
        hC _ (mem_closedBall_zero_iff.2 (max_le_max (hSM ω) (hM k ω))))
    have e1 : ∫ ω, trace (exp (H + θ • ∑ i ∈ insert k s, X i ω)) ∂μ =
        ∫ ω, ∫ ω', F (S ω, X k ω') ∂μ ∂μ := by
      calc _ = ∫ ω, F (S ω, X k ω) ∂μ := by
            refine integral_congr_ae (.of_forall fun ω => ?_)
            simp only [F, S]
            rw [Finset.sum_insert hk, smul_add]
            congr 2
            abel
        _ = ∫ p, F p ∂(μ.map S).prod (μ.map (X k)) := by
            rw [← hlaw, integral_map hpair.aemeasurable hF.measurable.aestronglyMeasurable]
        _ = ∫ x, ∫ y, F (x, y) ∂μ.map (X k) ∂μ.map S := integral_prod _ hFi
        _ = ∫ ω, ∫ y, F (S ω, y) ∂μ.map (X k) ∂μ :=
            integral_map hS.aemeasurable
              hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        _ = _ := by
            refine integral_congr_ae (.of_forall fun ω => ?_)
            exact integral_map (hX k).aemeasurable
              (hF.comp (by fun_prop : Continuous fun y => (S ω, y))).measurable.aestronglyMeasurable
    have hkt := transpose_meanSq (μ := μ) (hXt k)
    have hint : Integrable (fun ω => ∫ ω', F (S ω, X k ω') ∂μ) μ := by
      have h1 := hFi.integral_prod_left
      rw [integrable_map_measure hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        hS.aemeasurable] at h1
      refine h1.congr (.of_forall fun ω => ?_)
      exact integral_map (hX k).aemeasurable
        (hF.comp (by fun_prop : Continuous fun y => (S ω, y))).measurable.aestronglyMeasurable
    rw [e1, Finset.sum_insert hk, smul_add, ← add_assoc]
    refine le_trans (integral_mono hint ?_ fun ω => ?_)
      (ih (H := H + g • meanSq μ (X k)) (by rw [transpose_add, hH, transpose_smul, hkt]))
    · exact integrable_of_continuous_of_bounded hS hSM
        ((continuous_trace_exp (H + g • meanSq μ (X k))).comp (continuous_const_smul θ))
    · have h2 := integral_trace_exp_add_smul_le (hX k) (hXt k) (hM k) (h0 k) hθ hθM
        (H := H + θ • S ω) (by rw [transpose_add, hH, transpose_smul, hSt])
      refine h2.trans_eq ?_
      congr 2
      simp only [S]
      abel

/-- **Bernstein's inequality for matrices.** Let `X i` be independent random symmetric `n × n`
matrices with mean zero and operator norm at most `M`, and let `v > 0` be at least the operator norm
of `∑ i, E (X i)²`. Then `P (a ≤ ‖∑ i, X i‖) ≤ 2 n exp (- a² / (2 v + 2 M a / 3))` for all `a > 0`.
-/
theorem matrix_bernstein {ι : Type*} [Fintype ι] {X : ι → Ω → Matrix n n ℝ}
    (hX : ∀ i, Measurable (X i)) (hXt : ∀ i ω, (X i ω)ᵀ = X i ω) (hind : iIndepFun X μ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ i ω, ‖X i ω‖ ≤ M) (h0 : ∀ k i j, ∫ ω, X k ω i j ∂μ = 0) {v : ℝ}
    (hv0 : 0 < v) (hv : ‖∑ i, meanSq μ (X i)‖ ≤ v) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a ≤ ‖∑ i, X i ω‖} ≤
      2 * Fintype.card n * Real.exp (-(a ^ 2 / (2 * v + 2 * M * a / 3))) := by
  classical
  let D := v + M * a / 3
  have hD : 0 < D := by positivity
  let θ := a / D
  have hθ : 0 < θ := div_pos ha hD
  have hθM : θ * M < 3 := by
    have : θ * M = a * M / D := by ring
    rw [this, div_lt_iff₀ hD]
    simp only [D]
    linarith
  let S : Ω → Matrix n n ℝ := fun ω => ∑ i, X i ω
  have hS : Measurable S := Finset.measurable_fun_sum _ fun i _ => hX i
  have hSM : ∀ ω, ‖S ω‖ ≤ ∑ _i : ι, M := fun ω => norm_sum_le_of_le _ fun i _ => hM i ω
  have hSt : ∀ ω, (S ω)ᵀ = S ω := fun ω => by simp only [S, transpose_sum, hXt]
  let V := ∑ i, meanSq μ (X i)
  have hVt : Vᵀ = V := by
    simp only [V, transpose_sum]
    exact Finset.sum_congr rfl fun i _ => transpose_meanSq (hXt i)
  let g := θ ^ 2 / (2 * (1 - θ * M / 3))
  have hg : 0 ≤ g := by
    have : 0 < 1 - θ * M / 3 := by linarith
    positivity
  have hVg : trace (exp (0 + g • V)) ≤ Fintype.card n * Real.exp (g * v) := by
    rw [zero_add]
    refine trace_exp_le_card_mul_exp (by rw [transpose_smul, hVt]) ?_
    rw [norm_smul, Real.norm_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left hv hg
  have h1 : ∫ ω, trace (exp (θ • S ω)) ∂μ ≤ Fintype.card n * Real.exp (g * v) := by
    refine le_trans (le_of_eq ?_) ((integral_trace_exp_sum_le hX hXt hind hM h0 hθ.le hθM
      Finset.univ (H := 0) (by simp)).trans hVg)
    simp only [zero_add, S]
  have h2 : ∫ ω, trace (exp (θ • -S ω)) ∂μ ≤ Fintype.card n * Real.exp (g * v) := by
    have hind' : iIndepFun (fun i ω => -X i ω) μ :=
      hind.comp (fun _ Y => -Y) fun _ => measurable_neg
    have h3 := integral_trace_exp_sum_le (X := fun i ω => -X i ω) (M := M) (fun i => (hX i).neg)
      (fun i ω => by rw [transpose_neg, hXt]) hind' (fun i ω => by rw [norm_neg]; exact hM i ω)
      (fun k i j => by simp only [Matrix.neg_apply, integral_neg, h0, neg_zero]) hθ.le hθM
      Finset.univ (H := 0) (by simp)
    have h4 : ∀ i, meanSq μ (fun ω => -X i ω) = meanSq μ (X i) := fun i => by
      simp only [meanSq, neg_mul_neg]
    simp only [h4] at h3
    refine le_trans (le_of_eq ?_) (h3.trans hVg)
    simp only [zero_add, S, Finset.sum_neg_distrib]
  have i1 : ∀ t : ℝ, Integrable (fun ω => trace (exp (t • S ω))) μ := fun t => by
    have := integrable_of_continuous_of_bounded (μ := μ) hS hSM
      ((continuous_trace_exp (0 : Matrix n n ℝ)).comp (continuous_const_smul t))
    simpa only [Function.comp_def, zero_add] using this
  have i2 : Integrable (fun ω => trace (exp (θ • -S ω))) μ := by
    simpa only [smul_neg, neg_smul] using i1 (-θ)
  have hpos : ∀ Y : Matrix n n ℝ, Yᵀ = Y → 0 ≤ trace (exp Y) := fun Y hY =>
    (posDef_exp hY).posSemidef.trace_nonneg
  have h5 := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun ω => trace (exp (θ • S ω)) + trace (exp (θ • -S ω)))
    (.of_forall fun ω => add_nonneg (hpos _ (by rw [transpose_smul, hSt]))
      (hpos _ (by rw [transpose_smul, transpose_neg, hSt]))) ((i1 θ).add i2) (Real.exp (θ * a))
  rw [integral_add (i1 θ) i2] at h5
  have h6 : μ.real {ω | a ≤ ‖∑ i, X i ω‖} ≤
      μ.real {ω | Real.exp (θ * a) ≤ trace (exp (θ • S ω)) + trace (exp (θ • -S ω))} :=
    measureReal_mono fun ω hω => exp_le_trace_exp_add_trace_exp (hSt ω) ha hθ.le hω
  have h7 : Real.exp (θ * a) * μ.real {ω | a ≤ ‖∑ i, X i ω‖} ≤
      2 * Fintype.card n * Real.exp (g * v) := by
    have := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (θ * a)).le
    linarith
  have h8 : g * v - θ * a = -(a ^ 2 / (2 * v + 2 * M * a / 3)) := by
    have e1 : 1 - θ * M / 3 = v / D := by
      simp only [θ]
      field_simp
      simp only [D]
      ring
    have e2 : 2 * v + 2 * M * a / 3 = 2 * D := by
      simp only [D]
      ring
    simp only [g]
    rw [e1, e2]
    simp only [θ]
    field_simp
    ring
  rw [← h8, Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- **Bernstein's inequality for matrices**, for the deviation of a sum of independent random
symmetric matrices `X i` from its mean `∑ i, A i`: if `‖X i - A i‖ ≤ M` and `v > 0` is at least the
operator norm of `∑ i, E (X i - A i)²`, then
`P (a ≤ ‖∑ i, X i - ∑ i, A i‖) ≤ 2 n exp (- a² / (2 v + 2 M a / 3))` for all `a > 0`. -/
theorem matrix_bernstein_sub_mean {ι : Type*} [Fintype ι] {X : ι → Ω → Matrix n n ℝ}
    (hX : ∀ i, Measurable (X i)) (hXt : ∀ i ω, (X i ω)ᵀ = X i ω) (hind : iIndepFun X μ)
    {A : ι → Matrix n n ℝ} (hXi : ∀ k i j, Integrable (fun ω => X k ω i j) μ)
    (hA : ∀ k i j, ∫ ω, X k ω i j ∂μ = A k i j) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i ω, ‖X i ω - A i‖ ≤ M) {v : ℝ} (hv0 : 0 < v)
    (hv : ‖∑ i, meanSq μ (fun ω => X i ω - A i)‖ ≤ v) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a ≤ ‖∑ i, X i ω - ∑ i, A i‖} ≤
      2 * Fintype.card n * Real.exp (-(a ^ 2 / (2 * v + 2 * M * a / 3))) := by
  have hAt : ∀ k, (A k)ᵀ = A k := fun k => by
    ext i j
    rw [transpose_apply, ← hA, ← hA]
    congr 1
    funext ω
    rw [← transpose_apply (X k ω), hXt]
  have h := matrix_bernstein (X := fun i ω => X i ω - A i) (fun i => (hX i).sub_const _)
    (fun i ω => by rw [transpose_sub, hXt, hAt])
    (hind.comp (fun i Y => Y - A i) fun i => measurable_sub_const _) hM0 hM
    (fun k i j => by
      simp only [Matrix.sub_apply]
      rw [integral_sub (hXi k i j) (integrable_const _), hA]
      simp) hv0 hv ha
  simpa only [Finset.sum_sub_distrib] using h

end TopComb
