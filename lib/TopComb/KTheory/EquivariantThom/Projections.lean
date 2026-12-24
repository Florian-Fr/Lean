module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.ContinuousMap.Compact
public import TopComb.KTheory.EquivariantThom.Quantization

/-!
# The projections of a quantization

Let `P` be a space with a quantization. For a complex Banach space `V` the integral operator with
the kernel `Kₙ` is a projection `Pₙ = evalPoly ∘ coeffPoly` of `C(P, V)` onto the span of the
functions `mₖ v`. The norms of these projections are bounded, and `Pₙ` almost commutes with the
multiplication by a continuous function on `S`, for large `n`
(`TopComb.Quantization.eventually_norm_commutator_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped Classical

namespace TopComb.Quantization

variable {P S : Type} [TopologicalSpace P] [MeasureSpace P] [TopologicalSpace S]
  [Quantization P S] [CompactProbabilitySpace P]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The operator `v ↦ (s ↦ f(s) v)`. -/
def constSmul (f : C(P, ℂ)) : V →L[ℂ] C(P, V) :=
  LinearMap.mkContinuous
    { toFun v := ⟨fun s ↦ f s • v, f.continuous.smul continuous_const⟩
      map_add' v w := ContinuousMap.ext fun s ↦ smul_add _ _ _
      map_smul' c v := ContinuousMap.ext fun s ↦ smul_comm _ _ _ } ‖f‖ fun v ↦
    (ContinuousMap.norm_le _ (by positivity)).2 fun s ↦ (norm_smul_le _ _).trans
      (by gcongr; exact f.norm_coe_le_norm s)

theorem constSmul_apply (f : C(P, ℂ)) (v : V) (s : P) : constSmul f v s = f s • v := rfl

/-- The operator `φ ↦ ∫ f(s) φ(s) ds`. -/
def integralSmul (f : C(P, ℂ)) : C(P, V) →L[ℂ] V :=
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

theorem integralSmul_apply (f : C(P, ℂ)) (φ : C(P, V)) :
    integralSmul f φ = ∫ s, f s • φ s := rfl

variable (P V) in
/-- The embedding of the functions of degree `n`, `h ↦ ∑ₖ mₖ hₖ`. -/
def evalPoly (n : ℕ) : (Idx P n → V) →L[ℂ] C(P, V) :=
  ∑ k : Idx P n, constSmul ⟨mon n k, continuous_mon n k⟩ ∘L .proj k

variable (P V) in
/-- The coefficients of the projection onto the functions of degree `n`. -/
def coeffPoly (n : ℕ) : C(P, V) →L[ℂ] (Idx P n → V) :=
  .pi fun k ↦ integralSmul ⟨dual n k, continuous_dual n k⟩

theorem evalPoly_apply (n : ℕ) (h : Idx P n → V) (s : P) :
    evalPoly P V n h s = ∑ k : Idx P n, mon n k s • h k := by
  simp only [evalPoly, _root_.sum_apply, ContinuousMap.coe_sum, Finset.sum_apply]
  rfl

theorem coeffPoly_apply (n : ℕ) (φ : C(P, V)) (k : Idx P n) :
    coeffPoly P V n φ k = ∫ s, dual n k s • φ s := rfl

theorem coeffPoly_comp_evalPoly [CompleteSpace V] (n : ℕ) :
    coeffPoly P V n ∘L evalPoly P V n = .id ℂ (Idx P n → V) := by
  ext h j
  change ∫ s, dual n j s • evalPoly P V n h s = h j
  simp only [evalPoly_apply, smul_sum, smul_smul]
  rw [integral_finsetSum (f := fun (k : Idx P n) s ↦
    (dual n j s * mon n k s) • h k) _ fun k _ ↦ integrable_of_continuous
    (((continuous_dual n j).mul (continuous_mon n k)).smul continuous_const)]
  simp only [integral_smul_const, integral_dual_mul_mon]
  simp

/-- The projection `Pₙ` is the integral operator with the kernel `Kₙ`. -/
theorem evalPoly_coeffPoly_apply (n : ℕ) (φ : C(P, V)) (s : P) :
    (evalPoly P V n ∘L coeffPoly P V n) φ s = ∫ t, kernel n s t • φ t := by
  change evalPoly P V n (coeffPoly P V n φ) s = _
  simp only [evalPoly_apply, coeffPoly_apply, kernel, sum_smul, mul_smul]
  rw [integral_finsetSum (f := fun (k : Idx P n) t ↦
    mon n k s • dual n k t • φ t) _ fun k _ ↦ integrable_of_continuous
    (continuous_const.smul ((continuous_dual n k).smul φ.continuous))]
  exact sum_congr rfl fun k _ ↦ (integral_smul _ _).symm

theorem norm_integral_kernel_smul_le (n : ℕ) (s : P) {φ : P → V} (hφ : Continuous φ)
    {F : P → ℝ} (hF : Continuous F) (h : ∀ t, ‖φ t‖ ≤ F t) :
    ‖∫ t, kernel n s t • φ t‖ ≤ ∫ t, ‖kernel n s t‖ * F t := by
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (integrable_of_continuous ((continuous_kernel_right n s).smul hφ).norm)
    (integrable_of_continuous ((continuous_kernel_right n s).norm.mul hF)) fun t ↦ ?_)
  exact (norm_smul_le _ _).trans (by gcongr; exact h t)

theorem norm_evalPoly_comp_coeffPoly_le (n : ℕ) :
    ‖evalPoly P V n ∘L coeffPoly P V n‖ ≤ bound P := by
  have h0 : 0 ≤ bound P := by
    obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (volume : Measure P)
    exact (integral_nonneg fun _ ↦ norm_nonneg _).trans (integral_norm_kernel_le 0 s)
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun φ ↦ ?_
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun s ↦ ?_
  rw [evalPoly_coeffPoly_apply]
  refine (norm_integral_kernel_smul_le n s φ.continuous continuous_const
    φ.norm_coe_le_norm).trans ?_
  rw [integral_mul_const]
  gcongr
  exact integral_norm_kernel_le n s

/-! ### Multiplication operators -/

/-- The operator on `C(P, V)` given by a function with values in the operators on `V`. -/
def mulOp (f : C(P, V →L[ℂ] V)) : C(P, V) →L[ℂ] C(P, V) :=
  LinearMap.mkContinuous
    { toFun φ := ⟨fun s ↦ f s (φ s), f.continuous.clm_apply φ.continuous⟩
      map_add' φ ψ := ContinuousMap.ext fun s ↦ (f s).map_add _ _
      map_smul' c φ := ContinuousMap.ext fun s ↦ (f s).map_smul _ _ } ‖f‖ fun φ ↦
    (ContinuousMap.norm_le _ (by positivity)).2 fun s ↦ ((f s).le_opNorm _).trans
      (mul_le_mul (f.norm_coe_le_norm s) (φ.norm_coe_le_norm s) (norm_nonneg _) (norm_nonneg f))

theorem mulOp_apply (f : C(P, V →L[ℂ] V)) (φ : C(P, V)) (s : P) :
    mulOp f φ s = f s (φ s) := rfl

theorem norm_mulOp_le (f : C(P, V →L[ℂ] V)) : ‖mulOp f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _

theorem mulOp_mul (f g : C(P, V →L[ℂ] V)) : mulOp f * mulOp g = mulOp (f * g) := rfl

theorem continuous_mulOp : Continuous fun f : C(P, V →L[ℂ] V) ↦ mulOp f :=
  (LinearMap.mkContinuous (σ := RingHom.id ℂ)
    (E := C(P, V →L[ℂ] V)) (F := C(P, V) →L[ℂ] C(P, V))
    { toFun f := mulOp f
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } 1 fun f ↦ (norm_mulOp_le f).trans (one_mul _).ge).continuous

variable {X : Type*} [TopologicalSpace X]

/-- The multiplication operators of a continuous family of functions. -/
def familyOp (f : C(X × P, V →L[ℂ] V)) (x : X) : C(P, V) →L[ℂ] C(P, V) :=
  mulOp (f.curry x)

theorem familyOp_apply (f : C(X × P, V →L[ℂ] V)) (x : X) (φ : C(P, V)) (s : P) :
    familyOp f x φ s = f (x, s) (φ s) := rfl

theorem continuous_familyOp (f : C(X × P, V →L[ℂ] V)) : Continuous (familyOp f) :=
  continuous_mulOp.comp f.curry.continuous

variable [CompactSpace X]

theorem norm_familyOp_le (f : C(X × P, V →L[ℂ] V)) (x : X) : ‖familyOp f x‖ ≤ ‖f‖ :=
  (norm_mulOp_le _).trans
    ((ContinuousMap.norm_le _ (norm_nonneg f)).2 fun s ↦ f.norm_coe_le_norm (x, s))

variable [CompleteSpace V]

/-- **The projections `Pₙ` almost commute with functions on `X × S`.** Let `f` be a continuous
function on `X × P`, `X` compact, such that `f(x, s) = f(x, t)` if `s` and `t` have the same
image. Then the commutators of `Pₙ` and `f(x, ·)` converge to zero, uniformly in `x`. -/
theorem eventually_norm_commutator_le (f : C(X × P, V →L[ℂ] V))
    (hf : ∀ x (s t : P), proj s = proj t → f (x, s) = f (x, t)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x, ‖(evalPoly P V n ∘L coeffPoly P V n) * familyOp f x -
      familyOp f x * (evalPoly P V n ∘L coeffPoly P V n)‖ ≤ ε := by
  have h1 : Continuous fun p : X × P × P ↦ ‖f (p.1, p.2.2) - f (p.1, p.2.1)‖ := by
    fun_prop
  filter_upwards [eventually_integral_kernel_mul_le
    (F := fun x s t ↦ ‖f (x, t) - f (x, s)‖) h1 (fun _ _ _ ↦ norm_nonneg _)
    (fun x s t h ↦ by rw [hf x s t h, sub_self, norm_zero]) hε] with n hn x
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun φ ↦ ?_
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun s ↦ ?_
  have h2 : ((evalPoly P V n ∘L coeffPoly P V n) * familyOp f x -
      familyOp f x * (evalPoly P V n ∘L coeffPoly P V n)) φ s =
        ∫ t, kernel n s t • (f (x, t) - f (x, s)) (φ t) := by
    change (evalPoly P V n ∘L coeffPoly P V n) (familyOp f x φ) s -
      f (x, s) ((evalPoly P V n ∘L coeffPoly P V n) φ s) = _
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

end TopComb.Quantization
