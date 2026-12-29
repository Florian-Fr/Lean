module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Probability.Moments.MGFAnalytic
import TopComb.MeasureConcentration.Basic
import TopComb.MeasureConcentration.RotationPolynomials

/-!
# Concentration of measure on the rotation group

The group `SO(n)`, `n ≥ 3`, carries the Haar probability measure and the Hilbert–Schmidt distance
`‖x - y‖ = (∑ (x_ij - y_ij)²)^(1/2)`. A function with the Lipschitz constant `L` is sub-Gaussian
around its mean with the constant `4 L² / (n - 2)`. The same holds for the distance given by the
operator norm, which is not larger.

For a polynomial `f` in the entries of the matrix with mean zero let `w` be the solution of the
equation `Δ w = f` of Poisson. The maximum principle, applied to the square of the gradient of `w`,
bounds this gradient by that of `f`. The integral of `f e^(l f)` is the integral of
`-l ⟨∇w, ∇f⟩ e^(l f)`, and this gives a differential inequality for the Laplace transform of `f`.
A Lipschitz function is the limit of polynomials with the same Lipschitz constant, its convolutions
with the powers of `n + tr g`.

* `TopComb.hasSubgaussianMGF_specialOrthogonal`: Lipschitz functions.
* `TopComb.measureReal_specialOrthogonal_le`: if `A` has measure at least `1 / 2`, then the points
  at distance more than `t` from `A` have measure at most `exp (-(n - 2) t² / 32)`.
* `TopComb.measureReal_specialOrthogonal_opNorm_le`: the same for the operator norm.

## References

* M. Gromov and V. D. Milman, *A topological application of the isoperimetric inequality*, American
  Journal of Mathematics 105 (1983), 843–854.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.2.
-/

public section

open MeasureTheory MvPolynomial ProbabilityTheory TauCeti

open scoped Matrix NNReal

namespace TopComb

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The Hilbert–Schmidt distance -/

omit [DecidableEq ι] in
private theorem sum_sq_eq_trace (M : Matrix ι ι ℝ) : ∑ i, ∑ j, M i j ^ 2 = (M * Mᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]

private theorem mul_transpose_self (g : Matrix.specialOrthogonalGroup ι ℝ) :
    (g : Matrix ι ι ℝ) * (g : Matrix ι ι ℝ)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff ι ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 g.2).1

private theorem transpose_mul_self (g : Matrix.specialOrthogonalGroup ι ℝ) :
    (g : Matrix ι ι ℝ)ᵀ * (g : Matrix ι ι ℝ) = 1 :=
  (Matrix.mem_orthogonalGroup_iff' ι ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 g.2).1

private theorem sum_sq_mul_right (M : Matrix ι ι ℝ) (g : Matrix.specialOrthogonalGroup ι ℝ) :
    ∑ i, ∑ j, (M * (g : Matrix ι ι ℝ)) i j ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [sum_sq_eq_trace, sum_sq_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (g : Matrix ι ι ℝ), mul_transpose_self, Matrix.one_mul]

private theorem sum_sq_mul_left (g : Matrix.specialOrthogonalGroup ι ℝ) (M : Matrix ι ι ℝ) :
    ∑ i, ∑ j, ((g : Matrix ι ι ℝ) * M) i j ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [sum_sq_eq_trace, sum_sq_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, transpose_mul_self, Matrix.mul_one]

/-- The distance is invariant under the multiplication from the right. -/
private theorem sum_sq_sub_mul_right (x y g : Matrix.specialOrthogonalGroup ι ℝ) :
    ∑ i, ∑ j, (((x * g : Matrix.specialOrthogonalGroup ι ℝ) : Matrix ι ι ℝ) i j -
      ((y * g : Matrix.specialOrthogonalGroup ι ℝ) : Matrix ι ι ℝ) i j) ^ 2 =
        ∑ i, ∑ j, ((x : Matrix ι ι ℝ) i j - (y : Matrix ι ι ℝ) i j) ^ 2 := by
  have h := sum_sq_mul_right ((x : Matrix ι ι ℝ) - (y : Matrix ι ι ℝ)) g
  rw [Matrix.sub_mul] at h
  exact h

/-! ### The gradient of a Lipschitz polynomial -/

/-- The square of the gradient of a polynomial with the Lipschitz constant `L`. -/
private theorem rotationEval_matrixGrad_le {f : MvPolynomial (ι × ι) ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y : Matrix.specialOrthogonalGroup ι ℝ, |rotationEval f x - rotationEval f y| ≤
      L * √(∑ i, ∑ j, ((x : Matrix ι ι ℝ) i j - (y : Matrix ι ι ℝ) i j) ^ 2))
    (g : Matrix.specialOrthogonalGroup ι ℝ) :
    rotationEval (matrixGrad f f) g ≤ 4 * L ^ 2 := by
  let v : Matrix ι ι ℝ := fun a b => rotationEval (skewDeriv a b f) g
  have hv : vᵀ = -v := by
    ext a b
    change rotationEval (skewDeriv b a f) g = -rotationEval (skewDeriv a b f) g
    rw [skewDeriv_swap b a f]
    simp [rotationEval]
  set V := rotationEval (matrixGrad f f) g with hV
  have hVv : V = ∑ a, ∑ b, v a b ^ 2 := by
    rw [hV, rotationEval_matrixGrad]
    simp only [pow_two, v]
  -- the derivative of `f` in the direction of its gradient
  have h1 : HasDerivAt (fun s => rotationEval f (g * rotationExp hv s)) (V / 2) 0 := by
    refine (hasDerivAt_rotationEval_zero f hv g).congr_deriv ?_
    rw [matrixDeriv_eq_sum hv, hVv, Finset.sum_div]
    simp only [rotationEval, map_sum, map_mul, eval_C, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [v, rotationEval]
    ring
  have h2 : ∀ i j, HasDerivAt (fun s => ((g * rotationExp hv s :
      Matrix.specialOrthogonalGroup ι ℝ) : Matrix ι ι ℝ) i j)
        (((g : Matrix ι ι ℝ) * v) i j) 0 := fun i j => by
    have h3 := hasDerivAt_rotationEval_zero (X (i, j)) hv g
    simp only [rotationEval, eval_X, matrixDeriv_X, map_sum, map_mul, eval_C] at h3
    refine h3.congr_deriv ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h3 : |V / 2| ≤ L * √(∑ i, ∑ j, ((g : Matrix ι ι ℝ) * v) i j ^ 2) := by
    rw [hasDerivAt_iff_tendsto_slope] at h1
    have h4 : Filter.Tendsto (fun s => L * √(∑ i, ∑ j, slope (fun s => ((g * rotationExp hv s :
        Matrix.specialOrthogonalGroup ι ℝ) : Matrix ι ι ℝ) i j) 0 s ^ 2)) (nhdsWithin 0 {0}ᶜ)
        (nhds (L * √(∑ i, ∑ j, ((g : Matrix ι ι ℝ) * v) i j ^ 2))) := by
      refine Filter.Tendsto.const_mul _ ((Real.continuous_sqrt.tendsto _).comp ?_)
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      exact (hasDerivAt_iff_tendsto_slope.1 (h2 i j)).pow 2
    refine le_of_tendsto_of_tendsto h1.abs h4 (.of_forall fun s => ?_)
    have h5 := hf (g * rotationExp hv s) (g * rotationExp hv 0)
    simp only [slope_def_module, sub_zero, smul_eq_mul, abs_mul, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
  rw [sum_sq_mul_left, ← hVv] at h3
  have hV0 : 0 ≤ V := by
    rw [hVv]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  rw [abs_of_nonneg (by positivity)] at h3
  have h4 := Real.sq_sqrt hV0
  have h5 := Real.sqrt_nonneg V
  rcases h5.eq_or_lt with h6 | h6
  · rw [← h4, ← h6]
    nlinarith [sq_nonneg L]
  · have h7 : √V ≤ 2 * L := by
      refine le_of_mul_le_mul_right ?_ h6
      nlinarith
    rw [← h4]
    nlinarith

/-! ### The Laplace transform of a polynomial -/

/-- The Laplace transform of a polynomial with mean zero, for a nonnegative argument. -/
private theorem integral_exp_le_aux (hn : 3 ≤ Fintype.card ι) {f : MvPolynomial (ι × ι) ℝ}
    (hf : ∫ g, rotationEval f g ∂haarProb (Matrix.specialOrthogonalGroup ι ℝ) = 0) {V : ℝ}
    (hV : ∀ g, rotationEval (matrixGrad f f) g ≤ V) {l : ℝ} (hl : 0 ≤ l) :
    ∫ g, Real.exp (l * rotationEval f g) ∂haarProb (Matrix.specialOrthogonalGroup ι ℝ) ≤
      Real.exp (V / ((Fintype.card ι : ℝ) - 2) * l ^ 2 / 2) := by
  set c := V / ((Fintype.card ι : ℝ) - 2) with hc
  obtain ⟨w, hw⟩ := exists_matrixLaplace_eq hf
  set μ := haarProb (Matrix.specialOrthogonalGroup ι ℝ) with hμ
  set H : ℝ → ℝ := fun l => ∫ g, Real.exp (l * rotationEval f g) ∂μ with hH
  have hexp : integrableExpSet (rotationEval f) μ = Set.univ :=
    Set.eq_univ_of_forall fun l => integrable_haarProb_of_continuous (by fun_prop)
  have hd : ∀ l, HasDerivAt H (∫ g, rotationEval f g * Real.exp (l * rotationEval f g) ∂μ) l :=
    fun l => hasDerivAt_mgf (by rw [hexp, interior_univ]; exact Set.mem_univ l)
  have hbound : ∀ l, 0 ≤ l → ∫ g, rotationEval f g * Real.exp (l * rotationEval f g) ∂μ ≤
      c * l * H l := fun l hl => by
    have h1 := integral_matrixLaplace_mul_exp w f l
    simp only [hw] at h1
    rw [h1, neg_mul, ← mul_neg, ← integral_neg, mul_comm c l, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hl
    rw [hH, ← integral_const_mul]
    refine integral_mono (integrable_haarProb_of_continuous (by fun_prop))
      (integrable_haarProb_of_continuous (by fun_prop)) fun g => ?_
    have h2 := abs_rotationEval_matrixGrad_le hn hw hV g
    simp only [← neg_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact (neg_le_abs _).trans h2
  let G : ℝ → ℝ := fun l => H l * Real.exp (-(c * l ^ 2 / 2))
  have hG : ∀ l, HasDerivAt G ((∫ g, rotationEval f g * Real.exp (l * rotationEval f g) ∂μ -
      c * l * H l) * Real.exp (-(c * l ^ 2 / 2))) l := fun l => by
    have h1 : HasDerivAt (fun l : ℝ => -(c * l ^ 2 / 2)) (-(c * l)) l := by
      refine ((((hasDerivAt_pow 2 l).const_mul c).div_const 2).neg).congr_deriv ?_
      push_cast
      ring
    refine ((hd l).mul h1.exp).congr_deriv ?_
    ring
  have hanti : AntitoneOn G (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun l _ => (hG l).continuousAt.continuousWithinAt)
      (fun l _ => (hG l).differentiableAt.differentiableWithinAt) fun l hl => ?_
    rw [interior_Ici] at hl
    rw [(hG l).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hbound l (le_of_lt hl)))
      (Real.exp_pos _).le
  have h2 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hl) hl
  have h3 : G 0 = 1 := by simp [G, hH]
  rw [h3] at h2
  simp only [G, Real.exp_neg] at h2
  rwa [← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h2

/-- The Laplace transform of a polynomial around its mean. -/
private theorem integral_exp_sub_le (hn : 3 ≤ Fintype.card ι) (f : MvPolynomial (ι × ι) ℝ) {V : ℝ}
    (hV : ∀ g, rotationEval (matrixGrad f f) g ≤ V) (l : ℝ) :
    ∫ g, Real.exp (l * (rotationEval f g - ∫ x, rotationEval f x
      ∂haarProb (Matrix.specialOrthogonalGroup ι ℝ)))
        ∂haarProb (Matrix.specialOrthogonalGroup ι ℝ) ≤
      Real.exp (V / ((Fintype.card ι : ℝ) - 2) * l ^ 2 / 2) := by
  set m := ∫ x, rotationEval f x ∂haarProb (Matrix.specialOrthogonalGroup ι ℝ) with hm
  have h0 : ∀ (e : ℝ) g, rotationEval (C e * (f - C m)) g = e * (rotationEval f g - m) :=
    fun e g => by simp [rotationEval]
  have hmean : ∀ e : ℝ, ∫ g, rotationEval (C e * (f - C m)) g
      ∂haarProb (Matrix.specialOrthogonalGroup ι ℝ) = 0 := fun e => by
    simp only [h0]
    rw [integral_const_mul, integral_sub (integrable_haarProb_of_continuous (by fun_prop))
      (integrable_const _), ← hm, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hgrad : ∀ e : ℝ, e ^ 2 = 1 → ∀ g,
      rotationEval (matrixGrad (C e * (f - C m)) (C e * (f - C m))) g ≤ V := fun e he g => by
    refine le_trans (le_of_eq ?_) (hV g)
    have h1 : ∀ a b, skewDeriv a b (C e * (f - C m)) = C e * skewDeriv a b f := fun a b => by
      have h2 : ∀ x : ℝ, skewDeriv a b (C x) = 0 := fun x => by
        rw [← algebraMap_eq, Derivation.map_algebraMap]
      rw [Derivation.leibniz, h2, smul_zero, add_zero, map_sub, h2, sub_zero, smul_eq_mul]
    rw [rotationEval_matrixGrad, rotationEval_matrixGrad]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [h1]
    simp only [rotationEval, map_mul, eval_C]
    linear_combination (eval (fun q => (g : Matrix ι ι ℝ) q.1 q.2) (skewDeriv a b f)) ^ 2 * he
  rcases le_total 0 l with hl | hl
  · have h1 := integral_exp_le_aux hn (hmean 1) (hgrad 1 (by norm_num)) hl
    simpa only [h0, one_mul] using h1
  · have h1 := integral_exp_le_aux hn (hmean (-1)) (hgrad (-1) (by norm_num)) (neg_nonneg.2 hl)
    simpa only [h0, neg_mul, one_mul, mul_neg, neg_neg, neg_sq] using h1

/-! ### Approximation by polynomials -/

/-- The kernel `n + tr g` on `SO(n)`. -/
private noncomputable def traceKernel (g : Matrix.specialOrthogonalGroup ι ℝ) : ℝ :=
  Fintype.card ι + (g : Matrix ι ι ℝ).trace

private theorem continuous_traceKernel : Continuous (traceKernel (ι := ι)) :=
  continuous_const.add continuous_subtype_val.matrix_trace

private theorem sum_sq_add_smul_one (g : Matrix.specialOrthogonalGroup ι ℝ) {e : ℝ}
    (he : e ^ 2 = 1) : ∑ i, ∑ j, ((g : Matrix ι ι ℝ) + e • (1 : Matrix ι ι ℝ)) i j ^ 2 =
      2 * Fintype.card ι + 2 * e * (g : Matrix ι ι ℝ).trace := by
  rw [sum_sq_eq_trace, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, mul_transpose_self]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_one, Matrix.trace_transpose, smul_eq_mul]
  linear_combination (Fintype.card ι : ℝ) * he

private theorem traceKernel_nonneg (g : Matrix.specialOrthogonalGroup ι ℝ) :
    0 ≤ traceKernel g := by
  have h := sum_sq_add_smul_one g (e := 1) (by norm_num)
  have h1 : 0 ≤ ∑ i, ∑ j, ((g : Matrix ι ι ℝ) + (1 : ℝ) • (1 : Matrix ι ι ℝ)) i j ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  rw [traceKernel]
  linarith

private theorem traceKernel_one :
    traceKernel (1 : Matrix.specialOrthogonalGroup ι ℝ) = 2 * Fintype.card ι := by
  rw [traceKernel, Submonoid.coe_one, Matrix.trace_one]
  ring

private theorem traceKernel_lt {g : Matrix.specialOrthogonalGroup ι ℝ} (hg : g ≠ 1) :
    traceKernel g < traceKernel (1 : Matrix.specialOrthogonalGroup ι ℝ) := by
  have h := sum_sq_add_smul_one g (e := -1) (by norm_num)
  have h1 : 0 < ∑ i, ∑ j, ((g : Matrix ι ι ℝ) + (-1 : ℝ) • (1 : Matrix ι ι ℝ)) i j ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)
      fun h0 => hg (Subtype.ext ?_)
    ext i j
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg _).1 h0.symm i (Finset.mem_univ i)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).1 h2 j (Finset.mem_univ j)
    have h4 := pow_eq_zero_iff two_ne_zero |>.1 h3
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, neg_mul, one_mul] at h4
    exact add_neg_eq_zero.1 h4
  rw [traceKernel_one, traceKernel]
  linarith

/-- The convolution of a continuous function with a power of the kernel is a polynomial. -/
private theorem exists_rotationEval_eq_integral {f : Matrix.specialOrthogonalGroup ι ℝ → ℝ}
    (hf : Continuous f) (m : ℕ) : ∃ q : MvPolynomial (ι × ι) ℝ, ∀ x, rotationEval q x =
      ∫ g, f (x * g) * traceKernel g ^ m ∂haarProb (Matrix.specialOrthogonalGroup ι ℝ) := by
  let c : ι × ι → C(Matrix.specialOrthogonalGroup ι ℝ, ℝ) := fun q =>
    ⟨fun y => (y : Matrix ι ι ℝ) q.1 q.2, continuous_subtype_val.matrix_elem q.1 q.2⟩
  let P : MvPolynomial (ι × ι) C(Matrix.specialOrthogonalGroup ι ℝ, ℝ) :=
    (C (Fintype.card ι : C(Matrix.specialOrthogonalGroup ι ℝ, ℝ)) + ∑ q, C (c q) * X q) ^ m
  refine ⟨∑ s ∈ P.support, monomial s (∫ y, f y * P.coeff s y
    ∂haarProb (Matrix.specialOrthogonalGroup ι ℝ)), fun x => ?_⟩
  have h1 : ∀ y, ∑ s ∈ P.support, P.coeff s y * ∏ q ∈ s.support, (x : Matrix ι ι ℝ) q.1 q.2 ^ s q =
      traceKernel (x⁻¹ * y) ^ m := fun y => by
    let φ : C(Matrix.specialOrthogonalGroup ι ℝ, ℝ) →+* ℝ :=
      (Pi.evalRingHom (fun _ => ℝ) y).comp ContinuousMap.coeFnRingHom
    have h2 := eval₂_eq φ (fun q : ι × ι => (x : Matrix ι ι ℝ) q.1 q.2) P
    refine h2.symm.trans ?_
    have h3 : φ (Fintype.card ι : C(Matrix.specialOrthogonalGroup ι ℝ, ℝ)) = Fintype.card ι :=
      map_natCast φ _
    have h4 : ((x⁻¹ * y : Matrix.specialOrthogonalGroup ι ℝ) : Matrix ι ι ℝ) =
        (x : Matrix ι ι ℝ)ᵀ * (y : Matrix ι ι ℝ) := rfl
    simp only [P, eval₂_pow, eval₂_add, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, h3]
    rw [traceKernel, h4]
    congr 2
    rw [Fintype.sum_prod_type_right]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h3 := integral_mul_left_eq_self (μ := haarProb (Matrix.specialOrthogonalGroup ι ℝ))
    (fun y => f y * traceKernel (x⁻¹ * y) ^ m) x
  simp only [inv_mul_cancel_left] at h3
  rw [h3, rotationEval, map_sum]
  simp only [eval_monomial, Finsupp.prod, ← h1, Finset.mul_sum, ← integral_mul_const]
  rw [integral_finsetSum _ fun s _ => integrable_haarProb_of_continuous (by fun_prop)]
  simp only [mul_assoc]

private theorem metrizableSpace_specialOrthogonal :
    TopologicalSpace.MetrizableSpace (Matrix.specialOrthogonalGroup ι ℝ) :=
  have : TopologicalSpace.MetrizableSpace (Matrix ι ι ℝ) :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace (ι → ι → ℝ))
  Topology.IsEmbedding.subtypeVal.metrizableSpace

/-- A function with the Lipschitz constant `L` is a limit of polynomials with the same Lipschitz
constant and the same bound. -/
private theorem exists_tendsto_rotationEval [Nonempty ι]
    {f : Matrix.specialOrthogonalGroup ι ℝ → ℝ} (hc : Continuous f) {L B : ℝ}
    (hf : ∀ x y : Matrix.specialOrthogonalGroup ι ℝ, |f x - f y| ≤
      L * √(∑ i, ∑ j, ((x : Matrix ι ι ℝ) i j - (y : Matrix ι ι ℝ) i j) ^ 2))
    (hB : ∀ x, |f x| ≤ B) :
    ∃ q : ℕ → MvPolynomial (ι × ι) ℝ,
      (∀ m, ∀ x y : Matrix.specialOrthogonalGroup ι ℝ,
        |rotationEval (q m) x - rotationEval (q m) y| ≤
          L * √(∑ i, ∑ j, ((x : Matrix ι ι ℝ) i j - (y : Matrix ι ι ℝ) i j) ^ 2)) ∧
      (∀ m x, |rotationEval (q m) x| ≤ B) ∧
      ∀ x, Filter.Tendsto (fun m => rotationEval (q m) x) Filter.atTop (nhds (f x)) := by
  set μ := haarProb (Matrix.specialOrthogonalGroup ι ℝ) with hμ
  choose p hp using fun m => exists_rotationEval_eq_integral hc m
  have hK : ∀ m, Continuous fun g : Matrix.specialOrthogonalGroup ι ℝ => traceKernel g ^ m :=
    fun m => continuous_traceKernel.pow m
  have hZ : ∀ m, 0 < ∫ g, traceKernel g ^ m ∂μ := fun m => by
    rw [integral_pos_iff_support_of_nonneg (fun g => pow_nonneg (traceKernel_nonneg g) m)
      (integrable_haarProb_of_continuous (hK m))]
    refine (hK m).isOpen_support.measure_pos μ ⟨1, ?_⟩
    rw [Function.mem_support, traceKernel_one]
    positivity
  have hq : ∀ m x, rotationEval (C (∫ g, traceKernel g ^ m ∂μ)⁻¹ * p m) x =
      (∫ g, traceKernel g ^ m ∂μ)⁻¹ * ∫ g, f (x * g) * traceKernel g ^ m ∂μ := fun m x => by
    rw [← hp m x]
    simp [rotationEval]
  -- an average of a bounded function
  have havg : ∀ m (F : Matrix.specialOrthogonalGroup ι ℝ → ℝ) (D : ℝ), Continuous F →
      (∀ g, |F g| ≤ D) →
        |(∫ g, traceKernel g ^ m ∂μ)⁻¹ * ∫ g, F g * traceKernel g ^ m ∂μ| ≤ D := by
    intro m F D hF hD
    rw [abs_mul, abs_of_pos (inv_pos.2 (hZ m)), inv_mul_le_iff₀ (hZ m), mul_comm,
      ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono
      (integrable_haarProb_of_continuous (hF.mul (hK m)).abs)
      (integrable_haarProb_of_continuous (continuous_const.mul (hK m))) fun g => ?_)
    have h1 := pow_nonneg (traceKernel_nonneg g) m
    simp only [abs_mul, abs_of_nonneg h1]
    exact mul_le_mul_of_nonneg_right (hD g) h1
  refine ⟨fun m => C (∫ g, traceKernel g ^ m ∂μ)⁻¹ * p m, fun m x y => ?_, fun m x => ?_,
    fun x => ?_⟩
  · have h1 := havg m (fun g => f (x * g) - f (y * g)) _ (by fun_prop) fun g => by
      have h2 := hf (x * g) (y * g)
      rwa [sum_sq_sub_mul_right] at h2
    have h2 : ∀ z, Integrable (fun g => f (z * g) * traceKernel g ^ m) μ := fun z =>
      integrable_haarProb_of_continuous ((hc.comp (continuous_const_mul z)).mul (hK m))
    simp only [sub_mul] at h1
    rwa [integral_sub (h2 x) (h2 y), mul_sub, ← hq, ← hq] at h1
  · rw [hq]
    exact havg m _ B (by fun_prop) fun g => hB _
  · have := metrizableSpace_specialOrthogonal (ι := ι)
    have h1 := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
      (μ := μ) (s := Set.univ) (x₀ := (1 : Matrix.specialOrthogonalGroup ι ℝ))
      (g := fun g => f (x * g)) isCompact_univ continuous_traceKernel.continuousOn
      (fun g _ hg => traceKernel_lt hg) (fun g _ => traceKernel_nonneg g)
      (by rw [traceKernel_one]; positivity) (by simp) (by fun_prop)
    simp only [Measure.restrict_univ, mul_one, smul_eq_mul] at h1
    refine h1.congr fun m => ?_
    rw [hq]
    simp only [mul_comm]

/-! ### Concentration -/

omit [DecidableEq ι] in
private theorem continuous_hilbertSchmidt (M : Matrix ι ι ℝ) :
    Continuous fun N : Matrix ι ι ℝ => √(∑ i, ∑ j, (N i j - M i j) ^ 2) := by
  fun_prop

private theorem coe_card_sub_two {n : ℕ} (hn : 2 ≤ n) :
    (((n - 2 : ℕ) : ℝ≥0) : ℝ) = (n : ℝ) - 2 := by
  rw [NNReal.coe_natCast, Nat.cast_sub hn]
  norm_num

/-- **Concentration of Lipschitz functions on the rotation group** (J. Matoušek, *Lectures on
Discrete Geometry*, Section 14.2). Let `n ≥ 3`, and let `f` be a function on `SO(n)` with
`|f x - f y| ≤ L ‖x - y‖` for the Hilbert–Schmidt norm. With respect to the Haar probability measure
`f` is sub-Gaussian around its mean with the constant `4 L² / (n - 2)`. -/
theorem hasSubgaussianMGF_specialOrthogonal (hn : 3 ≤ Fintype.card ι)
    {f : Matrix.specialOrthogonalGroup ι ℝ → ℝ} {L : ℝ≥0}
    (hf : ∀ x y : Matrix.specialOrthogonalGroup ι ℝ, |f x - f y| ≤
      L * √(∑ i, ∑ j, ((x : Matrix ι ι ℝ) i j - (y : Matrix ι ι ℝ) i j) ^ 2)) :
    HasSubgaussianMGF (fun g => f g - ∫ x, f x ∂haarProb (Matrix.specialOrthogonalGroup ι ℝ))
      (4 * L ^ 2 / ((Fintype.card ι - 2 : ℕ) : ℝ≥0))
      (haarProb (Matrix.specialOrthogonalGroup ι ℝ)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hc : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun y => (Real.dist_eq _ _).trans_le (hf y x)) ?_
    have h1 := ((continuous_hilbertSchmidt (x : Matrix ι ι ℝ)).comp
      (continuous_subtype_val (p := (· ∈ Matrix.specialOrthogonalGroup ι ℝ)))).const_mul (L : ℝ)
    simpa using h1.tendsto x
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hB' : ∀ x, |f x| ≤ B := fun x => hB x (Set.mem_univ x)
  obtain ⟨q, hq1, hq2, hq3⟩ := exists_tendsto_rotationEval hc hf hB'
  refine ⟨fun l => integrable_haarProb_of_continuous (by fun_prop), fun l => ?_⟩
  set μ := haarProb (Matrix.specialOrthogonalGroup ι ℝ) with hμ
  have h1 : Filter.Tendsto (fun m => ∫ x, rotationEval (q m) x ∂μ) Filter.atTop
      (nhds (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun m => (continuous_rotationEval _).aestronglyMeasurable) (integrable_const B)
      (fun m => .of_forall fun x => hq2 m x) (.of_forall hq3)
  have hmean : ∀ m, |∫ x, rotationEval (q m) x ∂μ| ≤ B := fun m => by
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono (integrable_haarProb_of_continuous (continuous_rotationEval _).abs)
      (integrable_const B) (hq2 m)).trans ?_
    simp
  have h2 : Filter.Tendsto (fun m => ∫ g, Real.exp (l * (rotationEval (q m) g -
      ∫ x, rotationEval (q m) x ∂μ)) ∂μ) Filter.atTop
        (nhds (∫ g, Real.exp (l * (f g - ∫ x, f x ∂μ)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (|l| * (B + B)))
      (fun m => ?_) (integrable_const _) (fun m => .of_forall fun x => ?_)
      (.of_forall fun x => ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_eq_abs, Real.abs_exp]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg l)
      exact (abs_sub _ _).trans (add_le_add (hq2 m x) (hmean m))
    · exact (Real.continuous_exp.tendsto _).comp (((hq3 x).sub h1).const_mul l)
  refine le_of_tendsto h2 (.of_forall fun m => ?_)
  refine (integral_exp_sub_le hn (q m) (V := 4 * (L : ℝ) ^ 2)
    (rotationEval_matrixGrad_le L.2 (hq1 m)) l).trans (le_of_eq ?_)
  rw [NNReal.coe_div, coe_card_sub_two (by omega)]
  rfl

/-- **Concentration of measure on the rotation group** (J. Matoušek, *Lectures on Discrete
Geometry*, Section 14.2). Let `A` be a measurable subset of `SO(n)` whose Haar probability is at
least `1 / 2`. The rotations at Hilbert–Schmidt distance more than `t` from all elements of `A` have
probability at most `exp (-(n - 2) t² / 32)`. -/
theorem measureReal_specialOrthogonal_le {A : Set (Matrix.specialOrthogonalGroup ι ℝ)}
    (hA : MeasurableSet A)
    (hA2 : 1 / 2 ≤ (haarProb (Matrix.specialOrthogonalGroup ι ℝ)).real A) {t : ℝ} (ht : 0 ≤ t) :
    (haarProb (Matrix.specialOrthogonalGroup ι ℝ)).real {x | ∀ a ∈ A,
      t < √(∑ i, ∑ j, ((x : Matrix ι ι ℝ) i j - (a : Matrix ι ι ℝ) i j) ^ 2)} ≤
        Real.exp (-((Fintype.card ι : ℝ) - 2) * t ^ 2 / 32) := by
  rcases lt_or_ge (Fintype.card ι) 3 with hn | hn
  · refine measureReal_le_one.trans (Real.one_le_exp ?_)
    have h1 : (Fintype.card ι : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hn
    have h2 := mul_nonneg (sub_nonneg.2 h1) (sq_nonneg t)
    linarith
  let e : Matrix.specialOrthogonalGroup ι ℝ → EuclideanSpace ℝ (ι × ι) := fun x =>
    WithLp.toLp 2 fun q => (x : Matrix ι ι ℝ) q.1 q.2
  have he : ∀ x y, dist (e x) (e y) =
      √(∑ i, ∑ j, ((x : Matrix ι ι ℝ) i j - (y : Matrix ι ι ℝ) i j) ^ 2) := fun x y => by
    rw [EuclideanSpace.dist_eq, Fintype.sum_prod_type]
    simp only [e, Real.dist_eq, sq_abs]
  have hconc := @hasConcentration_of_hasSubgaussianMGF (Matrix.specialOrthogonalGroup ι ℝ)
    (PseudoMetricSpace.induced e inferInstance) _ (haarProb (Matrix.specialOrthogonalGroup ι ℝ)) _
    (4 * 1 ^ 2 / ((Fintype.card ι - 2 : ℕ) : ℝ≥0)) fun f hf => by
      refine hasSubgaussianMGF_specialOrthogonal hn fun x y => ?_
      have h1 := @LipschitzWith.dist_le_mul _ _ (PseudoMetricSpace.induced e inferInstance) _ _ _
        hf x y
      rw [Real.dist_eq] at h1
      exact h1.trans_eq (congrArg _ (he x y))
  set B : Set (Matrix.specialOrthogonalGroup ι ℝ) := {x | ∀ a ∈ A,
    t ≤ √(∑ i, ∑ j, ((x : Matrix ι ι ℝ) i j - (a : Matrix ι ι ℝ) i j) ^ 2)} with hB
  have hBm : MeasurableSet B := by
    have h1 : B = ⋂ a ∈ A, {x : Matrix.specialOrthogonalGroup ι ℝ |
        t ≤ √(∑ i, ∑ j, ((x : Matrix ι ι ℝ) i j - (a : Matrix ι ι ℝ) i j) ^ 2)} := by
      ext x
      simp [hB]
    rw [h1]
    exact (isClosed_biInter fun (a : Matrix.specialOrthogonalGroup ι ℝ) _ =>
      isClosed_le continuous_const ((continuous_hilbertSchmidt (a : Matrix ι ι ℝ)).comp
        continuous_subtype_val)).measurableSet
  refine (measureReal_mono (s₂ := B) fun x hx a ha => (hx a ha).le).trans ?_
  refine (hconc hA hBm hA2 ht fun a ha b hb => ?_).trans (le_of_eq (congrArg _ ?_))
  · refine (hb a ha).trans (le_of_eq ?_)
    rw [← he]
    exact dist_comm _ _
  · have hn' : (0 : ℝ) < (Fintype.card ι : ℝ) - 2 := by
      have : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
      linarith
    rw [NNReal.coe_div, coe_card_sub_two (by omega)]
    push_cast
    field_simp
    ring

/-- The operator norm is at most the Hilbert–Schmidt norm. -/
theorem norm_toEuclideanCLM_le (M : Matrix ι ι ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ √(∑ i, ∑ j, M i j ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  have h0 : 0 ≤ ∑ i, ∑ j, M i j ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have h1 : ∀ i, (Matrix.toEuclideanCLM (𝕜 := ℝ) M v) i ^ 2 ≤ (∑ j, M i j ^ 2) * ∑ j, v j ^ 2 :=
    fun i => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) fun j => v j
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine le_trans (Real.sqrt_le_sqrt ?_) (Real.sqrt_mul h0 _).le
  simp only [Real.norm_eq_abs, sq_abs]
  exact (Finset.sum_le_sum fun i _ => h1 i).trans_eq (Finset.sum_mul _ _ _).symm

/-- **Concentration of measure on the rotation group for the operator norm** (J. Matoušek, *Lectures
on Discrete Geometry*, Section 14.2). Let `A` be a measurable subset of `SO(n)` whose Haar
probability is at least `1 / 2`. The rotations at distance more than `t` from all elements of `A`,
measured by the operator norm of the difference, have probability at most
`exp (-(n - 2) t² / 32)`. -/
theorem measureReal_specialOrthogonal_opNorm_le {A : Set (Matrix.specialOrthogonalGroup ι ℝ)}
    (hA : MeasurableSet A)
    (hA2 : 1 / 2 ≤ (haarProb (Matrix.specialOrthogonalGroup ι ℝ)).real A) {t : ℝ} (ht : 0 ≤ t) :
    (haarProb (Matrix.specialOrthogonalGroup ι ℝ)).real {x | ∀ a ∈ A,
      t < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((x : Matrix ι ι ℝ) - (a : Matrix ι ι ℝ))‖} ≤
        Real.exp (-((Fintype.card ι : ℝ) - 2) * t ^ 2 / 32) :=
  (measureReal_mono (s₂ := {x : Matrix.specialOrthogonalGroup ι ℝ | ∀ a ∈ A,
    t < √(∑ i, ∑ j, ((x : Matrix ι ι ℝ) i j - (a : Matrix ι ι ℝ) i j) ^ 2)}) fun _ hx a ha =>
      (hx a ha).trans_le (norm_toEuclideanCLM_le _)).trans
    (measureReal_specialOrthogonal_le hA hA2 ht)

end TopComb
