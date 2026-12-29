module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TopComb.MeasureConcentration.MatrixDerivations
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Function.L2Space
import TopComb.LinAlg.SkewSymmetricExp

/-!
# Polynomials on the rotation group

A polynomial in the entries of a matrix defines a function on the rotation group `SO(n)`. Its
derivative along `s ↦ g exp (s X)`, for a skew-symmetric matrix `X`, is the function of the
polynomial `matrixDeriv X p`.

* `TopComb.hasDerivAt_rotationEval`: the derivative along a one-parameter subgroup.
* `TopComb.integral_matrixDeriv_mul_exp`: integration by parts for the Haar measure.
* `TopComb.rotationEval_matrixLaplace_nonpos`: the Laplace operator at a maximum.
* `TopComb.exists_matrixLaplace_eq`: a polynomial with mean zero is the Laplace operator of a
  polynomial, as functions on `SO(n)`.
* `TopComb.abs_rotationEval_matrixGrad_le`: the solution of this equation has a small gradient.

## References

* M. Ledoux, *The Concentration of Measure Phenomenon*, American Mathematical Society, 2001.
-/

public section

open MeasureTheory MvPolynomial NormedSpace TauCeti

open scoped Matrix

namespace TopComb

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The value of a polynomial in the entries of a matrix at an element of `SO(n)`. -/
@[expose]
noncomputable def rotationEval (p : MvPolynomial (ι × ι) ℝ)
    (g : Matrix.specialOrthogonalGroup ι ℝ) : ℝ :=
  eval (fun q => (g : Matrix ι ι ℝ) q.1 q.2) p

@[fun_prop]
theorem continuous_rotationEval (p : MvPolynomial (ι × ι) ℝ) : Continuous (rotationEval p) := by
  exact (MvPolynomial.continuous_eval p).comp (continuous_pi fun q =>
    continuous_subtype_val.matrix_elem q.1 q.2)

/-- The element `exp X` of `SO(n)` for a skew-symmetric matrix `X`. -/
noncomputable def rotationExp {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) (s : ℝ) :
    Matrix.specialOrthogonalGroup ι ℝ :=
  ⟨exp (s • A), by
    have h : (s • A)ᵀ = -(s • A) := by rw [Matrix.transpose_smul, hA, smul_neg]
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
    exact ⟨exp_transpose_mul_exp h, det_exp_of_skew h⟩⟩

@[simp]
theorem coe_rotationExp {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) (s : ℝ) :
    (rotationExp hA s : Matrix ι ι ℝ) = exp (s • A) := by
  rfl

@[simp]
theorem rotationExp_zero {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) : rotationExp hA 0 = 1 :=
  Subtype.ext (by simp)

section Deriv

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The derivative of the entries of `M exp (s X)`. -/
private theorem hasDerivAt_mul_exp_apply (M A : Matrix ι ι ℝ) (s : ℝ) (i j : ι) :
    HasDerivAt (fun s : ℝ => (M * exp (s • A)) i j) ((M * exp (s • A) * A) i j) s := by
  have h1 := (hasDerivAt_exp_smul_const A s).const_mul M
  rw [← mul_assoc] at h1
  exact (LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt s h1

/-- The derivative of a polynomial along `M exp (s X)`. -/
private theorem hasDerivAt_eval_mul_exp (p : MvPolynomial (ι × ι) ℝ) (M A : Matrix ι ι ℝ)
    (s : ℝ) :
    HasDerivAt (fun s : ℝ => eval (fun q => (M * exp (s • A)) q.1 q.2) p)
      (eval (fun q => (M * exp (s • A)) q.1 q.2) (matrixDeriv A p)) s := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← algebraMap_eq, Derivation.map_algebraMap, map_zero]
    simp only [algebraMap_eq, eval_C]
    exact hasDerivAt_const s a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p q hp =>
    obtain ⟨i, j⟩ := q
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul, eval_X, matrixDeriv_X, map_sum,
      eval_C]
    refine (hp.mul (hasDerivAt_mul_exp_apply M A s i j)).congr_deriv ?_
    rw [Matrix.mul_apply (M := M * exp (s • A)) (N := A)]
    rw [add_comm, mul_comm (eval _ (matrixDeriv A p))]
    simp only [mul_comm]

end Deriv

/-- **The derivative along a one-parameter subgroup.** -/
theorem hasDerivAt_rotationEval (p : MvPolynomial (ι × ι) ℝ) {A : Matrix ι ι ℝ} (hA : Aᵀ = -A)
    (g : Matrix.specialOrthogonalGroup ι ℝ) (s : ℝ) :
    HasDerivAt (fun s => rotationEval p (g * rotationExp hA s))
      (rotationEval (matrixDeriv A p) (g * rotationExp hA s)) s :=
  hasDerivAt_eval_mul_exp p g A s

theorem hasDerivAt_rotationEval_zero (p : MvPolynomial (ι × ι) ℝ) {A : Matrix ι ι ℝ}
    (hA : Aᵀ = -A) (g : Matrix.specialOrthogonalGroup ι ℝ) :
    HasDerivAt (fun s => rotationEval p (g * rotationExp hA s))
      (rotationEval (matrixDeriv A p) g) 0 := by
  simpa using hasDerivAt_rotationEval p hA g 0

/-- Polynomials with the same values on `SO(n)` have derivatives with the same values. -/
theorem rotationEval_matrixDeriv_congr {p q : MvPolynomial (ι × ι) ℝ}
    (h : ∀ g, rotationEval p g = rotationEval q g) {A : Matrix ι ι ℝ} (hA : Aᵀ = -A)
    (g : Matrix.specialOrthogonalGroup ι ℝ) :
    rotationEval (matrixDeriv A p) g = rotationEval (matrixDeriv A q) g := by
  have h1 := hasDerivAt_rotationEval_zero p hA g
  simp only [h] at h1
  exact h1.unique (hasDerivAt_rotationEval_zero q hA g)

omit [Fintype ι] in
theorem transpose_skewUnit (a b : ι) : (skewUnit a b)ᵀ = -skewUnit a b := by
  rw [skewUnit, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, neg_sub]

/-- A polynomial with vanishing gradient on `SO(n)` is constant on `SO(n)`. -/
theorem rotationEval_eq_of_matrixGrad_eq_zero {p : MvPolynomial (ι × ι) ℝ}
    (h : ∀ g, rotationEval (matrixGrad p p) g = 0) (g : Matrix.specialOrthogonalGroup ι ℝ) :
    rotationEval p g = rotationEval p 1 := by
  have h0 : ∀ a b g, rotationEval (skewDeriv a b p) g = 0 := fun a b g => by
    have h1 := h g
    simp only [rotationEval, matrixGrad, map_sum, map_mul] at h1
    rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => mul_self_nonneg _] at h1
    have h2 := h1 a (Finset.mem_univ a)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg _] at h2
    exact mul_self_eq_zero.1 (h2 b (Finset.mem_univ b))
  obtain ⟨B, hB, hexp⟩ := exists_skew_exp_eq g
  have hd : ∀ s, HasDerivAt (fun s => rotationEval p (1 * rotationExp hB s)) 0 s := fun s => by
    refine (hasDerivAt_rotationEval p hB 1 s).congr_deriv ?_
    rw [matrixDeriv_eq_sum hB, rotationEval]
    simp only [map_sum, map_mul]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    have h1 := h0 a b (1 * rotationExp hB s)
    rw [rotationEval] at h1
    rw [h1, mul_zero]
  have h1 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) 1 0
  have h2 : (1 : Matrix.specialOrthogonalGroup ι ℝ) * rotationExp hB 1 = g :=
    Subtype.ext (by simp [hexp])
  simpa [h2] using h1

/-! ### Integration by parts -/

/-- **Integration by parts on `SO(n)`.** The integral of the derivative of `p e^(l f)` in the
direction of a skew-symmetric matrix vanishes. -/
theorem integral_matrixDeriv_mul_exp (p f : MvPolynomial (ι × ι) ℝ) (l : ℝ) {A : Matrix ι ι ℝ}
    (hA : Aᵀ = -A) :
    ∫ g, (rotationEval (matrixDeriv A p) g + l * (rotationEval p g *
      rotationEval (matrixDeriv A f) g)) * Real.exp (l * rotationEval f g)
        ∂haarProb (Matrix.specialOrthogonalGroup ι ℝ) = 0 := by
  set μ := haarProb (Matrix.specialOrthogonalGroup ι ℝ)
  set F : Matrix.specialOrthogonalGroup ι ℝ → ℝ := fun g =>
    rotationEval p g * Real.exp (l * rotationEval f g) with hF
  set F' : Matrix.specialOrthogonalGroup ι ℝ → ℝ := fun g =>
    (rotationEval (matrixDeriv A p) g + l * (rotationEval p g *
      rotationEval (matrixDeriv A f) g)) * Real.exp (l * rotationEval f g) with hF'
  have hFc : Continuous F := by fun_prop
  have hFc' : Continuous F' := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hFc'.continuousOn
  have hd : ∀ g s, HasDerivAt (fun s => F (g * rotationExp hA s)) (F' (g * rotationExp hA s)) s :=
    fun g s => by
      refine ((hasDerivAt_rotationEval p hA g s).mul
        ((hasDerivAt_rotationEval f hA g s).const_mul l).exp).congr_deriv ?_
      simp only [hF']
      ring
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s g => F (g * rotationExp hA s)) (F' := fun s g => F' (g * rotationExp hA s))
    (x₀ := 0) (s := Set.univ) (bound := fun _ => C) Filter.univ_mem
    (.of_forall fun s => (hFc.comp (continuous_mul_const _)).aestronglyMeasurable)
    ((hFc.comp (continuous_mul_const _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (hFc'.comp (continuous_mul_const _)).aestronglyMeasurable
    (.of_forall fun g s _ => hC _ (Set.mem_univ _)) (integrable_const C)
    (.of_forall fun g s _ => hd g s)).2
  have h2 : ∀ s, ∫ g, F (g * rotationExp hA s) ∂μ = ∫ g, F g ∂μ := fun s =>
    integral_mul_right_eq_self F _
  simp only [h2, rotationExp_zero, mul_one] at h1
  exact h1.unique (hasDerivAt_const 0 _)

theorem rotationEval_matrixLaplace (p : MvPolynomial (ι × ι) ℝ)
    (g : Matrix.specialOrthogonalGroup ι ℝ) : rotationEval (matrixLaplace p) g =
      ∑ a, ∑ b, rotationEval (skewDeriv a b (skewDeriv a b p)) g := by
  simp only [rotationEval, matrixLaplace_apply, map_sum]

theorem rotationEval_matrixGrad (p q : MvPolynomial (ι × ι) ℝ)
    (g : Matrix.specialOrthogonalGroup ι ℝ) : rotationEval (matrixGrad p q) g =
      ∑ a, ∑ b, rotationEval (skewDeriv a b p) g * rotationEval (skewDeriv a b q) g := by
  simp only [rotationEval, matrixGrad, map_sum, map_mul]

/-- A continuous function on `SO(n)` is integrable. -/
theorem integrable_haarProb_of_continuous {F : Matrix.specialOrthogonalGroup ι ℝ → ℝ}
    (hF : Continuous F) : Integrable F (haarProb (Matrix.specialOrthogonalGroup ι ℝ)) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Integration by parts for the Laplace operator.** -/
theorem integral_matrixLaplace_mul_exp (p f : MvPolynomial (ι × ι) ℝ) (l : ℝ) :
    ∫ g, rotationEval (matrixLaplace p) g * Real.exp (l * rotationEval f g)
        ∂haarProb (Matrix.specialOrthogonalGroup ι ℝ) =
      -l * ∫ g, rotationEval (matrixGrad p f) g * Real.exp (l * rotationEval f g)
        ∂haarProb (Matrix.specialOrthogonalGroup ι ℝ) := by
  have h1 : ∑ a, ∑ b, ∫ g, (rotationEval (skewDeriv a b (skewDeriv a b p)) g + l *
      (rotationEval (skewDeriv a b p) g * rotationEval (skewDeriv a b f) g)) *
        Real.exp (l * rotationEval f g) ∂haarProb (Matrix.specialOrthogonalGroup ι ℝ) = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      integral_matrixDeriv_mul_exp (skewDeriv a b p) f l (transpose_skewUnit a b)
  have hi : ∀ a b, Integrable (fun g => (rotationEval (skewDeriv a b (skewDeriv a b p)) g + l *
      (rotationEval (skewDeriv a b p) g * rotationEval (skewDeriv a b f) g)) *
        Real.exp (l * rotationEval f g)) (haarProb (Matrix.specialOrthogonalGroup ι ℝ)) :=
    fun a b => integrable_haarProb_of_continuous (by fun_prop)
  rw [Finset.sum_congr rfl fun a _ => (integral_finsetSum _ fun b _ => hi a b).symm,
    ← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b] at h1
  rw [← integral_const_mul, ← sub_eq_zero, ← integral_sub
    (integrable_haarProb_of_continuous (by fun_prop))
    (integrable_haarProb_of_continuous (by fun_prop)), ← h1]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [rotationEval_matrixLaplace, rotationEval_matrixGrad, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-! ### The Laplace operator at a maximum -/

/-- The second derivative at a maximum is not positive. -/
private theorem nonpos_of_isMax {h h1 : ℝ → ℝ} {h2 : ℝ} (hd : ∀ s, HasDerivAt h (h1 s) s)
    (hd1 : HasDerivAt h1 h2 0) (hmax : ∀ s, h s ≤ h 0) : h2 ≤ 0 := by
  by_contra! hpos
  have hh1 : deriv h = h1 := funext fun s => (hd s).deriv
  have hloc : IsLocalMax h 0 := .of_forall hmax
  have h3 : IsLocalMin h 0 := isLocalMin_of_deriv_deriv_pos (by rwa [hh1, hd1.deriv])
    hloc.deriv_eq_zero (hd 0).continuousAt
  have h4 : h =ᶠ[nhds 0] fun _ => h 0 := by
    filter_upwards [h3] with s hs
    exact le_antisymm (hmax s) hs
  have h5 : h1 =ᶠ[nhds 0] fun _ => 0 := by
    filter_upwards [h4.eventuallyEq_nhds] with s hs
    exact (hd s).unique ((hasDerivAt_const s (h 0)).congr_of_eventuallyEq hs)
  have h6 := hd1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h5)
  exact hpos.ne' h6

/-- **The maximum principle.** At a maximum of a polynomial on `SO(n)` its Laplace operator is not
positive. -/
theorem rotationEval_matrixLaplace_nonpos {p : MvPolynomial (ι × ι) ℝ}
    {g : Matrix.specialOrthogonalGroup ι ℝ} (hg : ∀ x, rotationEval p x ≤ rotationEval p g) :
    rotationEval (matrixLaplace p) g ≤ 0 := by
  rw [rotationEval_matrixLaplace]
  refine Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b _ => ?_
  exact nonpos_of_isMax (hasDerivAt_rotationEval p (transpose_skewUnit a b) g)
    (hasDerivAt_rotationEval_zero (skewDeriv a b p) (transpose_skewUnit a b) g)
    fun s => by simpa using hg _

/-! ### The equation of Poisson -/

omit [DecidableEq ι] in
/-- The derivations do not raise the degree. -/
private theorem matrixDeriv_mem_restrictTotalDegree (A : Matrix ι ι ℝ) {d : ℕ}
    {p : MvPolynomial (ι × ι) ℝ} (hp : p ∈ restrictTotalDegree (ι × ι) ℝ d) :
    matrixDeriv A p ∈ restrictTotalDegree (ι × ι) ℝ d := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hsd : s.sum (fun _ e => e) ≤ d :=
    (le_totalDegree hs).trans ((mem_restrictTotalDegree _ _ _).1 hp)
  rw [matrixDeriv, mkDerivation_monomial]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q hq => ?_)
  rw [mem_restrictTotalDegree]
  dsimp only
  rw [smul_eq_mul]
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (∑ k, C (A k q.2) * X (q.1, k) : MvPolynomial (ι × ι) ℝ).totalDegree ≤ 1 := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X, zero_add]
  have h2 : (monomial (s - Finsupp.single q 1) (s q : ℝ)).totalDegree + 1 ≤ d := by
    have h3 : (monomial (s - Finsupp.single q 1) (s q : ℝ)).totalDegree ≤
        (s - Finsupp.single q 1).sum fun _ e => e := totalDegree_monomial_le _ _
    have h4 : (s - Finsupp.single q 1).sum (fun _ e => e) + 1 = s.sum fun _ e => e := by
      have h5 : s - Finsupp.single q 1 + Finsupp.single q 1 = s :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2
          (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hq)))
      nth_rw 2 [← h5]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    omega
  omega

private theorem matrixLaplace_mem_restrictTotalDegree {d : ℕ} {p : MvPolynomial (ι × ι) ℝ}
    (hp : p ∈ restrictTotalDegree (ι × ι) ℝ d) :
    matrixLaplace p ∈ restrictTotalDegree (ι × ι) ℝ d := by
  rw [matrixLaplace_apply]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    matrixDeriv_mem_restrictTotalDegree _ (matrixDeriv_mem_restrictTotalDegree _ hp)

/-- The function of a polynomial on `SO(n)` as an element of `L²`. -/
private noncomputable def rotationLp :
    MvPolynomial (ι × ι) ℝ →ₗ[ℝ] Lp ℝ 2 (haarProb (Matrix.specialOrthogonalGroup ι ℝ)) :=
  (ContinuousMap.toLp 2 (haarProb (Matrix.specialOrthogonalGroup ι ℝ)) ℝ).toLinearMap ∘ₗ
    { toFun := fun p => ⟨rotationEval p, continuous_rotationEval p⟩
      map_add' := fun p q => ContinuousMap.ext fun g => by simp [rotationEval]
      map_smul' := fun c p => ContinuousMap.ext fun g => by simp [rotationEval, smul_eval] }

private theorem inner_rotationLp (p q : MvPolynomial (ι × ι) ℝ) :
    inner ℝ (rotationLp p) (rotationLp q) = ∫ g, rotationEval p g * rotationEval q g
      ∂haarProb (Matrix.specialOrthogonalGroup ι ℝ) := by
  refine (ContinuousMap.inner_toLp _ _ _).trans (integral_congr_ae (.of_forall fun g => ?_))
  simp [mul_comm]

/-- **The equation of Poisson on `SO(n)`.** If the mean of the polynomial `f` over `SO(n)` is zero,
then there is a polynomial whose Laplace operator has the same values as `f` on `SO(n)`. -/
theorem exists_matrixLaplace_eq {f : MvPolynomial (ι × ι) ℝ}
    (hf : ∫ g, rotationEval f g ∂haarProb (Matrix.specialOrthogonalGroup ι ℝ) = 0) :
    ∃ w : MvPolynomial (ι × ι) ℝ, ∀ g, rotationEval (matrixLaplace w) g = rotationEval f g := by
  set V := restrictTotalDegree (ι × ι) ℝ f.totalDegree with hV
  have hfV : f ∈ V := (mem_restrictTotalDegree _ _ _).2 le_rfl
  set R : Submodule ℝ (Lp ℝ 2 (haarProb (Matrix.specialOrthogonalGroup ι ℝ))) :=
    V.map (rotationLp ∘ₗ matrixLaplace) with hR
  have hfin : FiniteDimensional ℝ R := inferInstance
  obtain ⟨w, hwV, hw⟩ := (Submodule.mem_map).1 (R.starProjection_apply_mem (rotationLp f))
  refine ⟨w, fun g => ?_⟩
  set p := f - matrixLaplace w with hp
  have hpV : p ∈ V := V.sub_mem hfV (matrixLaplace_mem_restrictTotalDegree hwV)
  have horth : inner ℝ (rotationLp p) (rotationLp (matrixLaplace p)) = 0 := by
    have h1 : rotationLp p = rotationLp f - R.starProjection (rotationLp f) := by
      rw [hp, map_sub, ← hw]
      rfl
    rw [h1, real_inner_comm]
    exact R.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hpV)
      (R.sub_starProjection_mem_orthogonal _)
  -- the gradient of `p` vanishes
  have hgrad : ∫ g, rotationEval (matrixGrad p p) g
      ∂haarProb (Matrix.specialOrthogonalGroup ι ℝ) = 0 := by
    have h1 := integral_matrixLaplace_mul_exp (p * p) f 0
    simp only [zero_mul, Real.exp_zero, mul_one, neg_zero] at h1
    have h2 : ∀ g, rotationEval (matrixLaplace (p * p)) g =
        2 * (rotationEval p g * rotationEval (matrixLaplace p) g) +
          2 * rotationEval (matrixGrad p p) g := fun g => by
      rw [matrixLaplace_mul]
      simp only [rotationEval, map_add, map_mul, map_ofNat]
      ring
    rw [inner_rotationLp] at horth
    simp only [h2] at h1
    rw [integral_add (integrable_haarProb_of_continuous (by fun_prop))
      (integrable_haarProb_of_continuous (by fun_prop)), integral_const_mul, integral_const_mul,
      horth] at h1
    linarith
  have hzero : ∀ g, rotationEval (matrixGrad p p) g = 0 := by
    have h1 : 0 ≤ rotationEval (matrixGrad p p) := fun g => by
      rw [rotationEval_matrixGrad]
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _
    have h2 := (integral_eq_zero_iff_of_nonneg h1
      (integrable_haarProb_of_continuous (continuous_rotationEval _))).1 hgrad
    exact fun g => congrFun ((continuous_rotationEval _).ae_eq_iff_eq _ continuous_zero |>.1 h2) g
  have hconst := rotationEval_eq_of_matrixGrad_eq_zero hzero
  have hint : ∫ g, rotationEval p g ∂haarProb (Matrix.specialOrthogonalGroup ι ℝ) = 0 := by
    have h1 : ∀ g, rotationEval p g = rotationEval f g - rotationEval (matrixLaplace w) g :=
      fun g => by simp [hp, rotationEval]
    have h2 := integral_matrixLaplace_mul_exp w f 0
    simp only [zero_mul, Real.exp_zero, mul_one, neg_zero] at h2
    simp only [h1]
    rw [integral_sub (integrable_haarProb_of_continuous (continuous_rotationEval _))
      (integrable_haarProb_of_continuous (continuous_rotationEval _)), hf, h2, sub_zero]
  simp only [hconst, integral_const, probReal_univ, one_smul] at hint
  have h3 := hconst g
  rw [hint, hp] at h3
  simp only [rotationEval, map_sub] at h3 ⊢
  linarith

/-- **The gradient of the solution of the equation of Poisson.** Let `f` and `w` be polynomials such
that the Laplace operator of `w` has the same values as `f` on `SO(n)`, `n ≥ 3`, and let the square
of the gradient of `f` be at most `V` on `SO(n)`. Then the product of the gradients of `w` and `f`
is at most `V / (n - 2)`. -/
theorem abs_rotationEval_matrixGrad_le (hn : 3 ≤ Fintype.card ι) {f w : MvPolynomial (ι × ι) ℝ}
    (hw : ∀ g, rotationEval (matrixLaplace w) g = rotationEval f g) {V : ℝ}
    (hV : ∀ g, rotationEval (matrixGrad f f) g ≤ V) (g : Matrix.specialOrthogonalGroup ι ℝ) :
    |rotationEval (matrixGrad w f) g| ≤ V / ((Fintype.card ι : ℝ) - 2) := by
  have hn' : (0 : ℝ) < (Fintype.card ι : ℝ) - 2 := by
    have : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  have hnn : ∀ (p : MvPolynomial (ι × ι) ℝ) g, 0 ≤ rotationEval (matrixGrad p p) g := fun p g => by
    rw [rotationEval_matrixGrad]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _
  -- the inequality of Cauchy and Schwarz
  have hcs : ∀ (p q : MvPolynomial (ι × ι) ℝ) g, rotationEval (matrixGrad p q) g ^ 2 ≤
      rotationEval (matrixGrad p p) g * rotationEval (matrixGrad q q) g := fun p q g => by
    simp only [rotationEval_matrixGrad, ← Fintype.sum_prod_type', ← pow_two]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  -- the maximum of the gradient of `w`
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (s := Set.univ)
    ⟨(1 : Matrix.specialOrthogonalGroup ι ℝ), Set.mem_univ _⟩
    (continuous_rotationEval (matrixGrad w w)).continuousOn
  have hx' : ∀ y, rotationEval (matrixGrad w w) y ≤ rotationEval (matrixGrad w w) x :=
    fun y => hx (Set.mem_univ y)
  set M := rotationEval (matrixGrad w w) x with hM
  have hmax := rotationEval_matrixLaplace_nonpos hx'
  have h1 : rotationEval (matrixGrad w (matrixLaplace w)) x = rotationEval (matrixGrad w f) x := by
    simp only [rotationEval_matrixGrad]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact congrArg _ (rotationEval_matrixDeriv_congr hw (transpose_skewUnit a b) x)
  have h2 : ((Fintype.card ι : ℝ) - 2) * M ≤
      ∑ c, ∑ d, ∑ a, ∑ b, rotationEval (skewDeriv a b (skewDeriv c d w)) x ^ 2 := by
    have h3 := sub_two_mul_le_sum_sq (v := fun a b => rotationEval (skewDeriv a b w) x)
      (H := fun a b c d => rotationEval (skewDeriv a b (skewDeriv c d w)) x)
      (fun a b => by rw [skewDeriv_swap a b w]; simp [rotationEval]) fun a b c d => by
        have h4 := congrArg (fun p => rotationEval p x) (skewDeriv_comm_sub a b c d w)
        have hite : ∀ (P : Prop) [Decidable P] (q : MvPolynomial (ι × ι) ℝ),
            rotationEval (if P then q else 0) x = if P then rotationEval q x else 0 :=
          fun P _ q => by split_ifs <;> simp [rotationEval]
        simp only [← hite]
        simpa only [rotationEval, map_sub, map_add] using h4
    refine le_trans (le_of_eq ?_) h3
    rw [hM, rotationEval_matrixGrad]
    simp only [pow_two]
  rw [matrixLaplace_matrixGrad] at hmax
  have h3 : rotationEval (2 * matrixGrad w (matrixLaplace w) + 2 * ∑ c, ∑ d, ∑ a, ∑ b,
      skewDeriv a b (skewDeriv c d w) ^ 2) x =
      2 * rotationEval (matrixGrad w (matrixLaplace w)) x + 2 * ∑ c, ∑ d, ∑ a, ∑ b,
        rotationEval (skewDeriv a b (skewDeriv c d w)) x ^ 2 := by
    simp only [rotationEval, map_add, map_mul, map_sum, map_pow, map_ofNat]
  rw [h3, h1] at hmax
  have hM0 : 0 ≤ M := hnn w x
  have hV0 : 0 ≤ V := (hnn f x).trans (hV x)
  have h4 : ((Fintype.card ι : ℝ) - 2) * M ≤ |rotationEval (matrixGrad w f) x| := by
    linarith [neg_abs_le (rotationEval (matrixGrad w f) x)]
  have h5 : ((Fintype.card ι : ℝ) - 2) ^ 2 * M ≤ V := by
    rcases hM0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact hV0
    · refine le_of_mul_le_mul_right ?_ h0
      calc ((Fintype.card ι : ℝ) - 2) ^ 2 * M * M = (((Fintype.card ι : ℝ) - 2) * M) ^ 2 := by ring
        _ ≤ |rotationEval (matrixGrad w f) x| ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hn'.le hM0) h4 2
        _ = rotationEval (matrixGrad w f) x ^ 2 := sq_abs _
        _ ≤ M * rotationEval (matrixGrad f f) x := hcs w f x
        _ ≤ M * V := mul_le_mul_of_nonneg_left (hV x) hM0
        _ = V * M := mul_comm _ _
  refine abs_le_of_sq_le_sq ?_ (div_nonneg hV0 hn'.le)
  refine (hcs w f g).trans ((mul_le_mul (hx' g) (hV g) (hnn f g) hM0).trans ?_)
  rw [div_pow, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h5 hV0]

end TopComb
