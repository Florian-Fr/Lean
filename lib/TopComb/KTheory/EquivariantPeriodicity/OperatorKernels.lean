module

public import TopComb.KTheory.EquivariantPeriodicity.CompressedInverse
public import TopComb.KTheory.EquivariantPeriodicity.IndexUnique

/-!
# Operators and kernels on the coordinate spaces

* `TopComb.SphereKernel.integral_norm_le_of_functional`: the `L¹`-norm of a continuous function on
  the parameter space is bounded by the norm of the functional which it defines on the continuous
  functions.
* `TopComb.SphereKernel.evalAt` and `TopComb.SphereKernel.coeffAt` are the integrands of the
  embedding of the homogeneous polynomials and of the projection onto them.
* `TopComb.BurnsideRing.ofOp`: operators between normed spaces as morphisms of vector spaces.
* `TopComb.BurnsideRing.integral_norm_linearForm_le`: kernels which define operators with a small
  norm are small in the sense of `TopComb.SphereKernel.KernelNull`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology MeasureTheory
open scoped Classical MonoidalCategory

namespace TopComb

/-! ### Kernels and their operators -/

namespace SphereKernel

/-- The `L¹`-norm of a continuous function is bounded by its norm as a functional on the continuous
functions. -/
theorem integral_norm_le_of_functional {f : Param → ℂ} (hf : Continuous f) {η : ℝ}
    (h : ∀ ψ : C(Param, ℂ), ‖∫ t, f t * ψ t‖ ≤ η * ‖ψ‖) : ∫ t, ‖f t‖ ≤ η := by
  have hη : 0 ≤ η := by
    have h1 := h 1
    rw [norm_one, mul_one] at h1
    exact (norm_nonneg _).trans h1
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hpos (t : Param) : 0 < ‖f t‖ + δ := by positivity
  let ψ : C(Param, ℂ) := ⟨fun t ↦ starRingEnd ℂ (f t) * ((‖f t‖ + δ)⁻¹ : ℝ),
    (Complex.continuous_conj.comp hf).mul (Complex.continuous_ofReal.comp
      ((hf.norm.add continuous_const).inv₀ fun t ↦ (hpos t).ne'))⟩
  have h1 : ‖ψ‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).2 fun t ↦ ?_
    change ‖starRingEnd ℂ (f t) * ((‖f t‖ + δ)⁻¹ : ℝ)‖ ≤ 1
    rw [norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 (hpos t).le), ← div_eq_mul_inv, div_le_one (hpos t)]
    linarith
  have h2 (t : Param) : f t * ψ t = ((‖f t‖ ^ 2 * (‖f t‖ + δ)⁻¹ : ℝ) : ℂ) := by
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

theorem integral_norm_entry_le {d : ℕ} {A : Param → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hA : Continuous A) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ φ : C(Param, Fin d → ℂ), ‖∫ t, A t (φ t)‖ ≤ η * ‖φ‖) (i j : Fin d) :
    ∫ t, ‖A t (Pi.single j 1) i‖ ≤ η := by
  refine integral_norm_le_of_functional (f := fun t ↦ A t (Pi.single j 1) i)
    ((continuous_apply i).comp (hA.clm_apply continuous_const)) fun ψ ↦ ?_
  let φ : C(Param, Fin d → ℂ) := ⟨fun t ↦ ψ t • Pi.single j 1, ψ.continuous.smul continuous_const⟩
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

variable (U) in
/-- The value of a homogeneous polynomial at a parameter as an operator on the coefficients. -/
def evalAt (n : ℕ) (s : Param) : (Fin (n + 1) → U) →L[ℂ] U :=
  ∑ k : Fin (n + 1), monomial n k s • .proj k

variable (U) in
/-- The operator `u ↦ (dualMonomial n k s • u)ₖ`. -/
def coeffAt (n : ℕ) (s : Param) : U →L[ℂ] (Fin (n + 1) → U) :=
  .pi fun k ↦ dualMonomial n k s • .id ℂ U

theorem evalAt_apply (n : ℕ) (s : Param) (h : Fin (n + 1) → U) :
    evalAt U n s h = evalPoly U n h s := by
  rw [evalPoly_apply, evalAt, _root_.sum_apply]
  rfl

theorem coeffAt_apply (n : ℕ) (s : Param) (u : U) (k : Fin (n + 1)) :
    coeffAt U n s u k = dualMonomial n k s • u := rfl

theorem continuous_evalAt (n : ℕ) : Continuous (evalAt U n) :=
  continuous_finsetSum _ fun k _ ↦ (continuous_monomial n k).smul continuous_const

theorem continuous_coeffAt (n : ℕ) : Continuous (coeffAt U n) := by
  have h (s : Param) : coeffAt U n s = ∑ k : Fin (n + 1), dualMonomial n k s •
      ContinuousLinearMap.single ℂ (fun _ : Fin (n + 1) ↦ U) k := by
    ext u j
    rw [coeffAt_apply, _root_.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
    · change _ = dualMonomial n j s • (Pi.single j u : Fin (n + 1) → U) j
      rw [Pi.single_eq_same]
    · intro k _ hk
      change dualMonomial n k s • (Pi.single k u : Fin (n + 1) → U) j = 0
      rw [Pi.single_eq_of_ne hk.symm, smul_zero]
    · exact fun hj ↦ (hj (Finset.mem_univ _)).elim
  rw [show coeffAt U n = _ from funext h]
  exact continuous_finsetSum _ fun k _ ↦ (continuous_dualMonomial n k).smul continuous_const

theorem coeffPoly_eq_integral [CompleteSpace U] (n : ℕ) (φ : C(Param, U)) :
    coeffPoly U n φ = ∫ t, coeffAt U n t (φ t) := by
  funext k
  have h := ContinuousLinearMap.integral_comp_comm (.proj k : (Fin (n + 1) → U) →L[ℂ] U)
    (integrable_of_continuous ((continuous_coeffAt n).clm_apply φ.continuous))
  exact h

theorem evalAt_comp_coeffAt (n : ℕ) (s t : Param) :
    evalAt U n s ∘L coeffAt U n t = kernel n s t • .id ℂ U := by
  ext1 u
  rw [ContinuousLinearMap.comp_apply, evalAt, _root_.sum_apply, kernel_eq_sum_fin]
  change ∑ k : Fin (n + 1), monomial n k s • dualMonomial n k t • u =
    (∑ k : Fin (n + 1), monomial n k s * dualMonomial n k t) • u
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ ↦ smul_smul _ _ _

theorem continuous_coeffAt_comp_evalAt (n : ℕ) :
    Continuous fun s ↦ coeffAt U n s ∘L evalAt U n s :=
  (continuous_coeffAt n).clm_comp (continuous_evalAt n)

theorem integral_coeffAt_comp_evalAt [CompleteSpace U] (n : ℕ) :
    ∫ s, coeffAt U n s ∘L evalAt U n s = .id ℂ _ := by
  rw [← coeffPoly_comp_evalPoly]
  ext1 h
  rw [ContinuousLinearMap.integral_apply
    (integrable_of_continuous (continuous_coeffAt_comp_evalAt n))]
  refine Eq.trans (integral_congr_ae (.of_forall fun s ↦ ?_)) (coeffPoly_eq_integral n _).symm
  exact congrArg (coeffAt U n s) (evalAt_apply n s h)

/-- The operators `M W b W' M` and `M P M`, for the multiplication operator `M` of a function `e`,
have the kernels `e(s) b(s, t) e(t)` and `Kₙ(s, t) e(s) e(t)`. -/
theorem integral_kernel_sub_apply [CompleteSpace U] (n : ℕ) (e : C(Param, U →L[ℂ] U))
    (b : (Fin (n + 1) → U) →L[ℂ] (Fin (n + 1) → U)) (φ : C(Param, U)) (s : Param) :
    ∫ t, (e s ∘L evalAt U n s ∘L b ∘L coeffAt U n t ∘L e t - kernel n s t • (e s ∘L e t)) (φ t) =
      (mulOp e * (evalPoly U n ∘L b ∘L coeffPoly U n) * mulOp e -
        mulOp e * (evalPoly U n ∘L coeffPoly U n) * mulOp e) φ s := by
  let ψ := mulOp e φ
  have c1 : Continuous fun t ↦ coeffAt U n t (ψ t) := (continuous_coeffAt n).clm_apply ψ.continuous
  have c2 : Continuous fun t ↦ kernel n s t • ψ t := (continuous_kernel_right n s).smul ψ.continuous
  let L := e s ∘L evalAt U n s ∘L b
  have h1 : ∫ t, L (coeffAt U n t (ψ t)) =
      (mulOp e * (evalPoly U n ∘L b ∘L coeffPoly U n) * mulOp e) φ s := by
    rw [ContinuousLinearMap.integral_comp_comm L (integrable_of_continuous c1),
      ← coeffPoly_eq_integral]
    change e s (evalAt U n s _) = e s (evalPoly U n _ s)
    rw [evalAt_apply]
    rfl
  have h2 : ∫ t, e s (kernel n s t • ψ t) =
      (mulOp e * (evalPoly U n ∘L coeffPoly U n) * mulOp e) φ s := by
    rw [ContinuousLinearMap.integral_comp_comm (e s) (integrable_of_continuous c2),
      ← evalPoly_coeffPoly_apply]
    rfl
  rw [_root_.sub_apply, ContinuousMap.sub_apply, ← h1, ← h2, ← integral_sub]
  · refine integral_congr_ae (.of_forall fun t ↦ ?_)
    change _ = L (coeffAt U n t (ψ t)) - e s (kernel n s t • ψ t)
    rw [map_smul]
    rfl
  · exact integrable_of_continuous (L.continuous.comp c1)
  · exact integrable_of_continuous ((e s).continuous.comp c2)

end Point

/-- The fibre integral of the composite of a continuous function with values in a normed space and a
linear map. -/
theorem fibreIntegral_linear {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    [FiniteDimensional ℂ N] {H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    {A : Param → N} (hA : Continuous A) (L : N →ₗ[ℂ] H) :
    fibreIntegral (fun s ↦ L (A s)) = L (∫ s, A s) := by
  have hc (l : H →ₗ[ℂ] ℂ) := (l ∘ₗ L).continuous_of_finiteDimensional
  have : CompleteSpace N := FiniteDimensional.completeSpace ℂ N
  refine ext_linearForm fun l ↦ ?_
  rw [apply_fibreIntegral fun l ↦ (hc l).comp hA]
  exact ContinuousLinearMap.integral_comp_comm (LinearMap.toContinuousLinearMap (l ∘ₗ L))
    (integrable_of_continuous hA)

end SphereKernel

namespace BurnsideRing

open _root_.TopComb.SphereKernel ContinuousBundle

universe u v

/-! ### Operators as morphisms -/

section Operators

/-- A continuous operator between finite-dimensional normed spaces as a morphism. -/
def ofOp {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] :
    (A →L[ℂ] B) →ₗ[ℂ] (FGModuleCat.of ℂ A ⟶ FGModuleCat.of ℂ B) where
  toFun T := FGModuleCat.ofHom T.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinates as a morphism. -/
def coordHom (V : FGModuleCat.{0} ℂ) : V ⟶ FGModuleCat.of ℂ (CoordSpace V) :=
  FGModuleCat.ofHom (coordEquiv V).toLinearMap

/-- The inverse of the coordinates as a morphism. -/
def coordInv (V : FGModuleCat.{0} ℂ) : FGModuleCat.of ℂ (CoordSpace V) ⟶ V :=
  FGModuleCat.ofHom (coordEquiv V).symm.toLinearMap

variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C] [FiniteDimensional ℂ C]

theorem ofOp_comp (S : A →L[ℂ] B) (T : B →L[ℂ] C) : ofOp S ≫ ofOp T = ofOp (T ∘L S) := rfl

theorem coordInv_comp_coordHom (V : FGModuleCat.{0} ℂ) (f : V ⟶ V) :
    coordInv V ≫ f ≫ coordHom V = ofOp (homOp V V f) := rfl

theorem homOp_coordHom_comp (V : FGModuleCat.{0} ℂ) (T : CoordSpace V →L[ℂ] CoordSpace V) :
    homOp V V (coordHom V ≫ ofOp T ≫ coordInv V) = T := by
  ext1 v
  obtain ⟨v, rfl⟩ := (coordEquiv V).surjective v
  rw [homOp_apply]
  exact (coordEquiv V).apply_symm_apply _

theorem matrixContinuous_ofOp {Y : Type*} [TopologicalSpace Y] {T : Y → A →L[ℂ] B}
    (hT : Continuous T) : MatrixContinuous fun y ↦ ofOp (T y) := fun l ↦
  (l ∘ₗ ofOp).continuous_of_finiteDimensional.comp hT

theorem exists_bound_linearForm {V : FGModuleCat.{0} ℂ} (l : (V ⟶ V) →ₗ[ℂ] ℂ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ h, ‖l h‖ ≤ c * ∑ j, ∑ i, ‖homOp V V h (Pi.single j 1) i‖ := by
  let q : (V ⟶ V) →ₗ[ℂ] (Fin (Module.finrank ℂ V) → Fin (Module.finrank ℂ V) → ℂ) :=
    LinearMap.pi fun j ↦ (ContinuousLinearMap.apply ℂ (CoordSpace V)
      (Pi.single j 1 : CoordSpace V)).toLinearMap ∘ₗ homOp V V
  have hq : LinearMap.ker q = ⊥ := by
    refine LinearMap.ker_eq_bot.2 fun f g h ↦ homOp_injective ?_
    refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℂ _).ext fun j ↦ ?_)
    rw [Pi.basisFun_apply]
    exact congrFun h j
  obtain ⟨g, hg⟩ := q.exists_leftInverse_of_injective hq
  let m := LinearMap.toContinuousLinearMap (l ∘ₗ g)
  refine ⟨‖m‖, norm_nonneg _, fun h ↦ ?_⟩
  have h1 : l h = m (q h) := congrArg l (LinearMap.congr_fun hg h).symm
  rw [h1]
  refine (m.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ ∑ i, ‖homOp V V h (Pi.single j 1) i‖)
    (fun j _ ↦ by positivity) (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun i ↦ ‖homOp V V h (Pi.single j 1) i‖)
    (fun i _ ↦ norm_nonneg _) (Finset.mem_univ i)

/-- A kernel with a small operator norm has small `L¹`-norms. -/
theorem integral_norm_linearForm_le {V : FGModuleCat.{0} ℂ} {D : Param → (V ⟶ V)}
    (hD : MatrixContinuous D) {l : (V ⟶ V) →ₗ[ℂ] ℂ} {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η)
    (hl : ∀ h, ‖l h‖ ≤ c * ∑ j, ∑ i, ‖homOp V V h (Pi.single j 1) i‖)
    (h : ∀ φ : C(Param, CoordSpace V), ‖∫ t, homOp V V (D t) (φ t)‖ ≤ η * ‖φ‖) :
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

end Operators

end BurnsideRing

end TopComb
