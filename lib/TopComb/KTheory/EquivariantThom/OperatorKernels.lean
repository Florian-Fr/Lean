module

public import TopComb.KTheory.EquivariantPeriodicity.OperatorKernels
public import TopComb.KTheory.EquivariantThom.IndexUnique

/-!
# Kernels and operators for a quantized space

The values `evalAt P U n s` and `coeffAt P U n s` of the functions `mₖ` and `dₖ` as operators, for a
Banach space `U`. If `b` is an operator between the coefficients of degree `n` and `e` is a function
with values in the operators of `U`, then the operator `e W b W' e` has the kernel
`e(s) evalAt(s) b coeffAt(t) e(t)` (`TopComb.Quantization.integral_kernel_sub_apply`). A kernel
whose operator on the continuous functions has a small norm is small in `L¹`
(`TopComb.EquivariantThom.integral_norm_linearForm_le`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology MeasureTheory
open scoped Classical MonoidalCategory

namespace TopComb

namespace Quantization

open SphereKernel (ext_linearForm)

variable {P S : Type} [TopologicalSpace P] [MeasureSpace P] [TopologicalSpace S]
  [Quantization P S] [CompactProbabilitySpace P]

/-- The `L¹`-norm of a continuous function is bounded by its norm as a functional on the continuous
functions. -/
theorem integral_norm_le_of_functional {f : P → ℂ} (hf : Continuous f) {η : ℝ}
    (h : ∀ ψ : C(P, ℂ), ‖∫ t, f t * ψ t‖ ≤ η * ‖ψ‖) : ∫ t, ‖f t‖ ≤ η := by
  have : Nonempty P := nonempty_of_isProbabilityMeasure (volume : Measure P)
  have hη : 0 ≤ η := by
    have h1 := h 1
    rw [norm_one, mul_one] at h1
    exact (norm_nonneg _).trans h1
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hpos (t : P) : 0 < ‖f t‖ + δ := by positivity
  let ψ : C(P, ℂ) := ⟨fun t ↦ starRingEnd ℂ (f t) * ((‖f t‖ + δ)⁻¹ : ℝ),
    (Complex.continuous_conj.comp hf).mul (Complex.continuous_ofReal.comp
      ((hf.norm.add continuous_const).inv₀ fun t ↦ (hpos t).ne'))⟩
  have h1 : ‖ψ‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).2 fun t ↦ ?_
    change ‖starRingEnd ℂ (f t) * ((‖f t‖ + δ)⁻¹ : ℝ)‖ ≤ 1
    rw [norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 (hpos t).le), ← div_eq_mul_inv, div_le_one (hpos t)]
    linarith
  have h2 (t : P) : f t * ψ t = ((‖f t‖ ^ 2 * (‖f t‖ + δ)⁻¹ : ℝ) : ℂ) := by
    change f t * (starRingEnd ℂ (f t) * _) = _
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have h3 : Continuous fun t ↦ ‖f t‖ ^ 2 * (‖f t‖ + δ)⁻¹ :=
    (hf.norm.pow 2).mul ((hf.norm.add continuous_const).inv₀ fun t ↦ (hpos t).ne')
  have h4 : ∫ t, ‖f t‖ ≤ (∫ t, ‖f t‖ ^ 2 * (‖f t‖ + δ)⁻¹) + δ := by
    have h5 : (∫ t, ‖f t‖ ^ 2 * (‖f t‖ + δ)⁻¹) + δ =
        ∫ t, (‖f t‖ ^ 2 * (‖f t‖ + δ)⁻¹ + δ) := by
      rw [integral_add (integrable_of_continuous h3) (integrable_const _)]
      simp
    rw [h5]
    refine integral_mono (integrable_of_continuous hf.norm)
      (integrable_of_continuous (h3.add continuous_const)) fun t ↦ ?_
    change ‖f t‖ ≤ ‖f t‖ ^ 2 * (‖f t‖ + δ)⁻¹ + δ
    rw [← div_eq_mul_inv, ← sub_le_iff_le_add, le_div_iff₀ (hpos t)]
    nlinarith
  have h5 : (∫ t, ‖f t‖ ^ 2 * (‖f t‖ + δ)⁻¹) ≤ η := by
    have h6 := h ψ
    simp only [h2] at h6
    rw [integral_complex_ofReal, Complex.norm_real] at h6
    exact (le_abs_self _).trans (h6.trans (mul_le_of_le_one_right hη h1))
  linarith

theorem integral_norm_entry_le {d : ℕ} {A : P → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hA : Continuous A) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ φ : C(P, Fin d → ℂ), ‖∫ t, A t (φ t)‖ ≤ η * ‖φ‖) (i j : Fin d) :
    ∫ t, ‖A t (Pi.single j 1) i‖ ≤ η := by
  refine integral_norm_le_of_functional (f := fun t ↦ A t (Pi.single j 1) i)
    ((continuous_apply i).comp (hA.clm_apply continuous_const)) fun ψ ↦ ?_
  let φ : C(P, Fin d → ℂ) := ⟨fun t ↦ ψ t • Pi.single j 1, ψ.continuous.smul continuous_const⟩
  have hφ : ‖φ‖ ≤ ‖ψ‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ by
    change ‖ψ t • (Pi.single j 1 : Fin d → ℂ)‖ ≤ _
    rw [norm_smul, Pi.norm_single, norm_one, mul_one]
    exact ψ.norm_coe_le_norm t
  have h2 : ∫ t, A t (Pi.single j 1) i * ψ t = (∫ t, A t (φ t)) i := by
    have h3 := ContinuousLinearMap.integral_comp_comm (.proj i : (Fin d → ℂ) →L[ℂ] ℂ)
      (integrable_of_continuous (hA.clm_apply φ.continuous))
    refine Eq.trans (integral_congr_ae (.of_forall fun t ↦ ?_)) h3
    change _ = A t (ψ t • Pi.single j 1) i
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [h2]
  exact (norm_le_pi_norm _ i).trans ((h φ).trans (by gcongr))

section Point

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]

variable (P U) in
/-- The value of a function of degree `n` at a point as an operator on the coefficients. -/
def evalAt (n : ℕ) (s : P) : (Idx P n → U) →L[ℂ] U :=
  ∑ k : Idx P n, mon n k s • .proj k

variable (P U) in
/-- The operator `u ↦ (dual n k s • u)ₖ`. -/
def coeffAt (n : ℕ) (s : P) : U →L[ℂ] (Idx P n → U) :=
  .pi fun k ↦ dual n k s • .id ℂ U

theorem evalAt_apply (n : ℕ) (s : P) (h : Idx P n → U) :
    evalAt P U n s h = evalPoly P U n h s := by
  rw [evalPoly_apply, evalAt, _root_.sum_apply]
  rfl

omit [CompactProbabilitySpace P] in
theorem coeffAt_apply (n : ℕ) (s : P) (u : U) (k : Idx P n) :
    coeffAt P U n s u k = dual n k s • u := rfl

omit [CompactProbabilitySpace P] in
theorem continuous_evalAt (n : ℕ) : Continuous (evalAt P U n) :=
  continuous_finsetSum _ fun k _ ↦ (continuous_mon n k).smul continuous_const

omit [CompactProbabilitySpace P] in
theorem continuous_coeffAt (n : ℕ) : Continuous (coeffAt P U n) := by
  have h (s : P) : coeffAt P U n s = ∑ k : Idx P n, dual n k s •
      ContinuousLinearMap.single ℂ (fun _ : Idx P n ↦ U) k := by
    ext u j
    rw [coeffAt_apply, _root_.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
    · change _ = dual n j s • (Pi.single j u : Idx P n → U) j
      rw [Pi.single_eq_same]
    · intro k _ hk
      change dual n k s • (Pi.single k u : Idx P n → U) j = 0
      rw [Pi.single_eq_of_ne hk.symm, smul_zero]
    · exact fun hj ↦ (hj (Finset.mem_univ _)).elim
  rw [show coeffAt P U n = _ from funext h]
  exact continuous_finsetSum _ fun k _ ↦ (continuous_dual n k).smul continuous_const

theorem coeffPoly_eq_integral [CompleteSpace U] (n : ℕ) (φ : C(P, U)) :
    coeffPoly P U n φ = ∫ t, coeffAt P U n t (φ t) := by
  funext k
  have h := ContinuousLinearMap.integral_comp_comm (.proj k : (Idx P n → U) →L[ℂ] U)
    (integrable_of_continuous ((continuous_coeffAt n).clm_apply φ.continuous))
  exact h

omit [CompactProbabilitySpace P] in
theorem evalAt_comp_coeffAt (n : ℕ) (s t : P) :
    evalAt P U n s ∘L coeffAt P U n t = kernel n s t • .id ℂ U := by
  ext1 u
  rw [ContinuousLinearMap.comp_apply, evalAt, _root_.sum_apply, kernel]
  change ∑ k : Idx P n, mon n k s • dual n k t • u =
    (∑ k : Idx P n, mon n k s * dual n k t) • u
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ ↦ smul_smul _ _ _

omit [CompactProbabilitySpace P] in
theorem continuous_coeffAt_comp_evalAt (n : ℕ) :
    Continuous fun s ↦ coeffAt P U n s ∘L evalAt P U n s :=
  (continuous_coeffAt n).clm_comp (continuous_evalAt n)

theorem integral_coeffAt_comp_evalAt [CompleteSpace U] (n : ℕ) :
    ∫ s, coeffAt P U n s ∘L evalAt P U n s = .id ℂ _ := by
  rw [← coeffPoly_comp_evalPoly]
  ext1 h
  rw [ContinuousLinearMap.integral_apply
    (integrable_of_continuous (continuous_coeffAt_comp_evalAt n))]
  refine Eq.trans (integral_congr_ae (.of_forall fun s ↦ ?_)) (coeffPoly_eq_integral n _).symm
  exact congrArg (coeffAt P U n s) (evalAt_apply n s h)

/-- The operators `M W b W' M` and `M P M`, for the multiplication operator `M` of a function `e`,
have the kernels `e(s) b(s, t) e(t)` and `Kₙ(s, t) e(s) e(t)`. -/
theorem integral_kernel_sub_apply [CompleteSpace U] (n : ℕ) (e : C(P, U →L[ℂ] U))
    (b : (Idx P n → U) →L[ℂ] (Idx P n → U)) (φ : C(P, U)) (s : P) :
    ∫ t, (e s ∘L evalAt P U n s ∘L b ∘L coeffAt P U n t ∘L e t -
        kernel n s t • (e s ∘L e t)) (φ t) =
      (mulOp e * (evalPoly P U n ∘L b ∘L coeffPoly P U n) * mulOp e -
        mulOp e * (evalPoly P U n ∘L coeffPoly P U n) * mulOp e) φ s := by
  let ψ := mulOp e φ
  have c1 : Continuous fun t ↦ coeffAt P U n t (ψ t) :=
    (continuous_coeffAt n).clm_apply ψ.continuous
  have c2 : Continuous fun t ↦ kernel n s t • ψ t := (continuous_kernel_right n s).smul ψ.continuous
  let L := e s ∘L evalAt P U n s ∘L b
  have h1 : ∫ t, L (coeffAt P U n t (ψ t)) =
      (mulOp e * (evalPoly P U n ∘L b ∘L coeffPoly P U n) * mulOp e) φ s := by
    rw [ContinuousLinearMap.integral_comp_comm L (integrable_of_continuous c1),
      ← coeffPoly_eq_integral]
    change e s (evalAt P U n s _) = e s (evalPoly P U n _ s)
    rw [evalAt_apply]
    rfl
  have h2 : ∫ t, e s (kernel n s t • ψ t) =
      (mulOp e * (evalPoly P U n ∘L coeffPoly P U n) * mulOp e) φ s := by
    rw [ContinuousLinearMap.integral_comp_comm (e s) (integrable_of_continuous c2),
      ← evalPoly_coeffPoly_apply]
    rfl
  rw [_root_.sub_apply, ContinuousMap.sub_apply, ← h1, ← h2, ← integral_sub]
  · refine integral_congr_ae (.of_forall fun t ↦ ?_)
    change _ = L (coeffAt P U n t (ψ t)) - e s (kernel n s t • ψ t)
    rw [map_smul]
    rfl
  · exact integrable_of_continuous (L.continuous.comp c1)
  · exact integrable_of_continuous ((e s).continuous.comp c2)

end Point

/-- The fibre integral of the composite of a continuous function with values in a normed space and a
linear map. -/
theorem fibreIntegral_linear {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    [FiniteDimensional ℂ N] {H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    {A : P → N} (hA : Continuous A) (L : N →ₗ[ℂ] H) :
    fibreIntegral (fun s ↦ L (A s)) = L (∫ s, A s) := by
  have hc (l : H →ₗ[ℂ] ℂ) := (l ∘ₗ L).continuous_of_finiteDimensional
  have : CompleteSpace N := FiniteDimensional.completeSpace ℂ N
  refine ext_linearForm fun l ↦ ?_
  rw [apply_fibreIntegral fun l ↦ (hc l).comp hA]
  exact ContinuousLinearMap.integral_comp_comm (LinearMap.toContinuousLinearMap (l ∘ₗ L))
    (integrable_of_continuous hA)

end Quantization

namespace EquivariantThom

open BurnsideRing ContinuousBundle Quantization
open SphereKernel (continuous_linear_comp)

variable {P S : Type} [TopologicalSpace P] [MeasureSpace P] [TopologicalSpace S]
  [Quantization P S] [CompactProbabilitySpace P]

/-- A kernel with a small operator norm has small `L¹`-norms. -/
theorem integral_norm_linearForm_le {V : FGModuleCat.{0} ℂ} {D : P → (V ⟶ V)}
    (hD : MatrixContinuous D) {l : (V ⟶ V) →ₗ[ℂ] ℂ} {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η)
    (hl : ∀ h, ‖l h‖ ≤ c * ∑ j, ∑ i, ‖homOp V V h (Pi.single j 1) i‖)
    (h : ∀ φ : C(P, CoordSpace V), ‖∫ t, homOp V V (D t) (φ t)‖ ≤ η * ‖φ‖) :
    ∫ t, ‖l (D t)‖ ≤ c * ((Module.finrank ℂ V : ℝ) * (Module.finrank ℂ V * η)) := by
  have hcont := continuous_linear_comp hD (homOp V V)
  have hc1 (i j) : Continuous fun t ↦ homOp V V (D t) (Pi.single j 1) i :=
    (continuous_apply i).comp (hcont.clm_apply continuous_const)
  have h1 (i j) : ∫ t, ‖homOp V V (D t) (Pi.single j 1) i‖ ≤ η :=
    integral_norm_entry_le hcont hη h i j
  have i1 (i j) : Integrable fun t ↦ ‖homOp V V (D t) (Pi.single j 1) i‖ :=
    integrable_of_continuous (hc1 i j).norm
  calc ∫ t, ‖l (D t)‖ ≤ ∫ t, c * ∑ j, ∑ i, ‖homOp V V (D t) (Pi.single j 1) i‖ :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ i1 i j).const_mul c)
          (.of_forall fun t ↦ hl (D t))
    _ = c * ∑ j, ∑ i, ∫ t, ‖homOp V V (D t) (Pi.single j 1) i‖ := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
          integrable_finsetSum _ fun i _ ↦ i1 i j]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun i _ ↦ i1 i j
    _ ≤ c * ∑ j : Fin (Module.finrank ℂ V), ∑ i : Fin (Module.finrank ℂ V), η := by
        gcongr with j _ i _
        exact h1 i j
    _ = _ := by simp

end EquivariantThom

end TopComb
