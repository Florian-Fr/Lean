module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.ContinuousMap.Compact
public import TopComb.KTheory.EquivariantPeriodicity.SphereKernel

/-!
# The projection onto vector-valued homogeneous polynomials

Let `V` be a complex Banach space. The homogeneous polynomials of degree `n` in two variables with
coefficients in `V` are embedded into the continuous functions on the parameter space of the
projective line by `SphereKernel.evalPoly n`, and `SphereKernel.coeffPoly n` is a left inverse. The
composite `Pₙ` is the integral operator with the kernel `Kₙ`; its norm is at most `2`.

For a continuous function `f` on `X × S²` with values in the operators on `V`, `X` compact, the
commutators `Pₙ f(x, ·) - f(x, ·) Pₙ` converge to zero in the operator norm, uniformly in `x`
(`SphereKernel.eventually_norm_commutator_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset

namespace TopComb.SphereKernel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The operator `v ↦ (s ↦ f(s) v)`. -/
def constSmul (f : C(Param, ℂ)) : V →L[ℂ] C(Param, V) :=
  LinearMap.mkContinuous
    { toFun v := ⟨fun s ↦ f s • v, f.continuous.smul continuous_const⟩
      map_add' v w := ContinuousMap.ext fun s ↦ smul_add _ _ _
      map_smul' c v := ContinuousMap.ext fun s ↦ smul_comm _ _ _ } ‖f‖ fun v ↦
    (ContinuousMap.norm_le _ (by positivity)).2 fun s ↦ (norm_smul_le _ _).trans
      (by gcongr; exact f.norm_coe_le_norm s)

theorem constSmul_apply (f : C(Param, ℂ)) (v : V) (s : Param) : constSmul f v s = f s • v := rfl

/-- The operator `φ ↦ ∫ f(s) φ(s) ds`. -/
def integralSmul (f : C(Param, ℂ)) : C(Param, V) →L[ℂ] V :=
  LinearMap.mkContinuous
    { toFun φ := ∫ s, f s • φ s
      map_add' φ ψ := by
        simp only [ContinuousMap.add_apply, smul_add]
        exact integral_add (integrable_of_continuous (f.continuous.smul φ.continuous))
          (integrable_of_continuous (f.continuous.smul ψ.continuous))
      map_smul' c φ := by
        simp only [ContinuousMap.smul_apply, RingHom.id_apply]
        rw [← integral_smul]
        exact integral_congr_ae (.of_forall fun s ↦ smul_comm _ _ _) } ‖f‖ fun φ ↦ by
    refine (norm_integral_le_of_norm_le_const (C := ‖f‖ * ‖φ‖) (.of_forall fun s ↦ ?_)).trans
      (by simp)
    exact (norm_smul_le _ _).trans
      (mul_le_mul (f.norm_coe_le_norm s) (φ.norm_coe_le_norm s) (norm_nonneg _) (norm_nonneg f))

theorem integralSmul_apply (f : C(Param, ℂ)) (φ : C(Param, V)) :
    integralSmul f φ = ∫ s, f s • φ s := rfl

variable (V) in
/-- The embedding of the homogeneous polynomials of degree `n`, `h ↦ ∑ₖ s₀ᵏ s₁ⁿ⁻ᵏ hₖ`. -/
def evalPoly (n : ℕ) : (Fin (n + 1) → V) →L[ℂ] C(Param, V) :=
  ∑ k : Fin (n + 1), constSmul ⟨monomial n k, continuous_monomial n k⟩ ∘L .proj k

variable (V) in
/-- The coefficients of the projection onto the homogeneous polynomials of degree `n`. -/
def coeffPoly (n : ℕ) : C(Param, V) →L[ℂ] (Fin (n + 1) → V) :=
  .pi fun k ↦ integralSmul ⟨dualMonomial n k, continuous_dualMonomial n k⟩

theorem evalPoly_apply (n : ℕ) (h : Fin (n + 1) → V) (s : Param) :
    evalPoly V n h s = ∑ k : Fin (n + 1), monomial n k s • h k := by
  simp only [evalPoly, _root_.sum_apply, ContinuousMap.coe_sum, Finset.sum_apply]
  rfl

theorem coeffPoly_apply (n : ℕ) (φ : C(Param, V)) (k : Fin (n + 1)) :
    coeffPoly V n φ k = ∫ s, dualMonomial n k s • φ s := rfl

theorem coeffPoly_comp_evalPoly [CompleteSpace V] (n : ℕ) :
    coeffPoly V n ∘L evalPoly V n = .id ℂ (Fin (n + 1) → V) := by
  ext h j
  change ∫ s, dualMonomial n j s • evalPoly V n h s = h j
  simp only [evalPoly_apply, smul_sum, smul_smul]
  rw [integral_finsetSum (f := fun (k : Fin (n + 1)) s ↦
    (dualMonomial n j s * monomial n k s) • h k) _ fun k _ ↦ integrable_of_continuous
    (((continuous_dualMonomial n j).mul (continuous_monomial n k)).smul continuous_const)]
  simp only [integral_smul_const, integral_dualMonomial_mul_monomial
    (Nat.lt_succ_iff.1 (Fin.is_lt _)) (Nat.lt_succ_iff.1 (Fin.is_lt _)), Fin.val_inj]
  simp

theorem kernel_eq_sum_fin (n : ℕ) (s t : Param) :
    kernel n s t = ∑ k : Fin (n + 1), monomial n k s * dualMonomial n k t := by
  rw [kernel_eq_sum, Finset.sum_range]

/-- The projection `Pₙ` is the integral operator with the kernel `Kₙ`. -/
theorem evalPoly_coeffPoly_apply (n : ℕ) (φ : C(Param, V)) (s : Param) :
    (evalPoly V n ∘L coeffPoly V n) φ s = ∫ t, kernel n s t • φ t := by
  change evalPoly V n (coeffPoly V n φ) s = _
  simp only [evalPoly_apply, coeffPoly_apply, kernel_eq_sum_fin, sum_smul, mul_smul]
  rw [integral_finsetSum (f := fun (k : Fin (n + 1)) t ↦
    monomial n k s • dualMonomial n k t • φ t) _ fun k _ ↦ integrable_of_continuous
    (continuous_const.smul ((continuous_dualMonomial n k).smul φ.continuous))]
  exact sum_congr rfl fun k _ ↦ (integral_smul _ _).symm

theorem norm_integral_kernel_smul_le (n : ℕ) (s : Param) {φ : Param → V} (hφ : Continuous φ)
    {F : Param → ℝ} (hF : Continuous F) (h : ∀ t, ‖φ t‖ ≤ F t) :
    ‖∫ t, kernel n s t • φ t‖ ≤ ∫ t, ‖kernel n s t‖ * F t := by
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (integrable_of_continuous ((continuous_kernel_right n s).smul hφ).norm)
    (integrable_of_continuous ((continuous_kernel_right n s).norm.mul hF)) fun t ↦ ?_)
  exact (norm_smul_le _ _).trans (by gcongr; exact h t)

theorem norm_evalPoly_comp_coeffPoly_le (n : ℕ) : ‖evalPoly V n ∘L coeffPoly V n‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun φ ↦ ?_
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun s ↦ ?_
  rw [evalPoly_coeffPoly_apply]
  refine (norm_integral_kernel_smul_le n s φ.continuous continuous_const
    φ.norm_coe_le_norm).trans ?_
  rw [integral_mul_const]
  gcongr
  exact integral_norm_kernel_le n s

/-! ### Multiplication operators -/

/-- The operator on `C([0,1]², V)` given by a function with values in the operators on `V`. -/
def mulOp (f : C(Param, V →L[ℂ] V)) : C(Param, V) →L[ℂ] C(Param, V) :=
  LinearMap.mkContinuous
    { toFun φ := ⟨fun s ↦ f s (φ s), f.continuous.clm_apply φ.continuous⟩
      map_add' φ ψ := ContinuousMap.ext fun s ↦ (f s).map_add _ _
      map_smul' c φ := ContinuousMap.ext fun s ↦ (f s).map_smul _ _ } ‖f‖ fun φ ↦
    (ContinuousMap.norm_le _ (by positivity)).2 fun s ↦ ((f s).le_opNorm _).trans
      (mul_le_mul (f.norm_coe_le_norm s) (φ.norm_coe_le_norm s) (norm_nonneg _) (norm_nonneg f))

theorem mulOp_apply (f : C(Param, V →L[ℂ] V)) (φ : C(Param, V)) (s : Param) :
    mulOp f φ s = f s (φ s) := rfl

theorem norm_mulOp_le (f : C(Param, V →L[ℂ] V)) : ‖mulOp f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _

theorem mulOp_mul (f g : C(Param, V →L[ℂ] V)) : mulOp f * mulOp g = mulOp (f * g) := rfl

theorem continuous_mulOp : Continuous fun f : C(Param, V →L[ℂ] V) ↦ mulOp f :=
  (LinearMap.mkContinuous (σ := RingHom.id ℂ)
    (E := C(Param, V →L[ℂ] V)) (F := C(Param, V) →L[ℂ] C(Param, V))
    { toFun f := mulOp f
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } 1 fun f ↦ (norm_mulOp_le f).trans (one_mul _).ge).continuous

variable {X : Type*} [TopologicalSpace X]

/-- The multiplication operators of a continuous family of functions. -/
def familyOp (f : C(X × Param, V →L[ℂ] V)) (x : X) : C(Param, V) →L[ℂ] C(Param, V) :=
  mulOp (f.curry x)

theorem familyOp_apply (f : C(X × Param, V →L[ℂ] V)) (x : X) (φ : C(Param, V)) (s : Param) :
    familyOp f x φ s = f (x, s) (φ s) := rfl

theorem continuous_familyOp (f : C(X × Param, V →L[ℂ] V)) : Continuous (familyOp f) :=
  continuous_mulOp.comp f.curry.continuous

variable [CompactSpace X]

theorem norm_familyOp_le (f : C(X × Param, V →L[ℂ] V)) (x : X) : ‖familyOp f x‖ ≤ ‖f‖ :=
  (norm_mulOp_le _).trans
    ((ContinuousMap.norm_le _ (norm_nonneg f)).2 fun s ↦ f.norm_coe_le_norm (x, s))

variable [CompleteSpace V]

/-- **The projections `Pₙ` almost commute with functions on `X × S²`.** Let `f` be a continuous
function on `X × [0,1]²`, `X` compact, such that `f(x, s) = f(x, t)` if `|⟨s, t⟩| = 1`. Then the
commutators of `Pₙ` and `f(x, ·)` converge to zero, uniformly in `x`. -/
theorem eventually_norm_commutator_le (f : C(X × Param, V →L[ℂ] V))
    (hf : ∀ x s t, ‖pairing s t‖ = 1 → f (x, s) = f (x, t)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x, ‖(evalPoly V n ∘L coeffPoly V n) * familyOp f x -
      familyOp f x * (evalPoly V n ∘L coeffPoly V n)‖ ≤ ε := by
  have h1 : Continuous fun p : X × Param × Param ↦ ‖f (p.1, p.2.2) - f (p.1, p.2.1)‖ := by
    fun_prop
  filter_upwards [eventually_integral_kernel_mul_le
    (F := fun x s t ↦ ‖f (x, t) - f (x, s)‖) h1 (fun _ _ _ ↦ norm_nonneg _)
    (fun x s t h ↦ by rw [hf x s t h, sub_self, norm_zero]) hε] with n hn x
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun φ ↦ ?_
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun s ↦ ?_
  have h2 : ((evalPoly V n ∘L coeffPoly V n) * familyOp f x -
      familyOp f x * (evalPoly V n ∘L coeffPoly V n)) φ s =
        ∫ t, kernel n s t • (f (x, t) - f (x, s)) (φ t) := by
    change (evalPoly V n ∘L coeffPoly V n) (familyOp f x φ) s -
      f (x, s) ((evalPoly V n ∘L coeffPoly V n) φ s) = _
    have h4 := ContinuousLinearMap.integral_comp_comm (f (x, s)) (φ := fun t ↦ kernel n s t • φ t)
      (integrable_of_continuous ((continuous_kernel_right n s).smul φ.continuous))
    rw [evalPoly_coeffPoly_apply, evalPoly_coeffPoly_apply, ← h4, ← integral_sub]
    · refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [familyOp_apply, map_smul, _root_.sub_apply, smul_sub]
    · exact integrable_of_continuous ((continuous_kernel_right n s).smul
        (familyOp f x φ).continuous)
    · exact integrable_of_continuous ((f (x, s)).continuous.comp
        ((continuous_kernel_right n s).smul φ.continuous))
  rw [h2]
  have h3 : Continuous fun t ↦ ‖f (x, t) - f (x, s)‖ := by fun_prop
  refine (norm_integral_kernel_smul_le n s (F := fun t ↦ ‖f (x, t) - f (x, s)‖ * ‖φ‖) (by fun_prop)
    (h3.mul continuous_const) fun t ↦ ?_).trans ?_
  · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact φ.norm_coe_le_norm t)
  · simp only [← mul_assoc]
    rw [integral_mul_const]
    gcongr
    exact hn x s

end TopComb.SphereKernel
