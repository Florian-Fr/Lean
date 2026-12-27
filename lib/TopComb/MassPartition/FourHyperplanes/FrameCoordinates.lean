module

public import TopComb.MassPartition.FourHyperplanes.GaussianExpansion
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Gaussian Walsh coefficients in coordinates adapted to the hyperplanes

Let `b` be an orthonormal basis of `ℝ^d` such that the normals `u₀, …, u_{d-1}` have a lower
triangular matrix with positive diagonal in the basis `b`. The substitution
`wᵢ = (⟪uᵢ, x⟫ − aᵢ)/⟪uᵢ, bᵢ⟫` preserves the volume and gives
`∫ ∏_{i ∈ I} sign(⟪uᵢ, x⟫ − aᵢ) exp(-‖x‖²/2) dx = ∫ ∏_{i ∈ I} sign(wᵢ) exp(-‖w + Mw + β‖²/2) dw`
with a strictly lower triangular matrix `M` and a vector `β` (`integral_signProd_mul_exp_eq`,
`frameParam_mem_strictLower`). The pair `(M, β)` tends to zero if the normals become orthonormal
and the offsets tend to zero (`tendsto_frameParam`). It takes the place of the Gram matrix of the
normals in Section 2 of arXiv:2608.23312.

The basis `b` is obtained from the Gram–Schmidt process
(`inner_gramSchmidtOrthonormalBasis_self_nonneg`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace TopComb.MassPartition

variable {d : ℕ}

/-- The Gram–Schmidt basis of a family has nonnegative inner products with the family. -/
theorem inner_gramSchmidtOrthonormalBasis_self_nonneg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (h : Module.finrank ℝ V = Fintype.card (Fin d))
    (f : Fin d → V) (i : Fin d) :
    0 ≤ inner ℝ (InnerProductSpace.gramSchmidtOrthonormalBasis h f i) (f i) := by
  by_cases hi : InnerProductSpace.gramSchmidtNormed ℝ f i = 0
  · rw [InnerProductSpace.inner_gramSchmidtOrthonormalBasis_eq_zero h hi]
  · rw [InnerProductSpace.gramSchmidtOrthonormalBasis_apply h hi,
      InnerProductSpace.gramSchmidtNormed, real_inner_smul_left]
    refine mul_nonneg (by simp) ?_
    nth_rw 1 [InnerProductSpace.gramSchmidt_def'' ℝ f i]
    rw [inner_add_right, inner_sum, Finset.sum_eq_zero, add_zero]
    · exact real_inner_self_nonneg
    · intro j hj
      rw [real_inner_smul_right, InnerProductSpace.gramSchmidt_orthogonal ℝ f
        (Finset.mem_Iio.mp hj).ne', mul_zero]

/-- The matrix of the normals in the basis `b`, with rows scaled to have diagonal one. -/
def frameMatrix (b : Fin d → E d) (u : Fin d → E d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => inner ℝ (u i) (b j) / inner ℝ (u i) (b i)

/-- The offsets of the hyperplanes, scaled as in `frameMatrix`. -/
def frameOffset (b : Fin d → E d) (u : Fin d → E d) (a : Fin d → ℝ) : E d :=
  WithLp.toLp 2 fun i => a i / inner ℝ (u i) (b i)

/-- The perturbation `(T⁻¹ − 1, T⁻¹ c)` for the scaled matrix `T` and the scaled offsets `c`. -/
def frameParam (b : Fin d → E d) (u : Fin d → E d) (a : Fin d → ℝ) :
    (E d →L[ℝ] E d) × E d :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (frameMatrix b u)⁻¹ - 1,
    Matrix.toEuclideanCLM (𝕜 := ℝ) (frameMatrix b u)⁻¹ (frameOffset b u a))

variable {b : OrthonormalBasis (Fin d) ℝ (E d)} {u : Fin d → E d}

theorem frameMatrix_blockTriangular (hlow : ∀ i j, i < j → inner ℝ (b j) (u i) = 0) :
    (frameMatrix b u).BlockTriangular OrderDual.toDual := by
  intro i j hij
  rw [frameMatrix, Matrix.of_apply, real_inner_comm, hlow i j hij, zero_div]

theorem frameMatrix_diag (hpos : ∀ i, 0 < inner ℝ (b i) (u i)) (i : Fin d) :
    frameMatrix b u i i = 1 := by
  rw [frameMatrix, Matrix.of_apply, real_inner_comm]
  exact div_self (hpos i).ne'

theorem det_frameMatrix (hlow : ∀ i j, i < j → inner ℝ (b j) (u i) = 0)
    (hpos : ∀ i, 0 < inner ℝ (b i) (u i)) : (frameMatrix b u).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (frameMatrix_blockTriangular hlow)]
  simp [frameMatrix_diag hpos]

/-- The linear part of the perturbation is strictly lower triangular in the standard basis. -/
theorem frameParam_mem_strictLower (hlow : ∀ i j, i < j → inner ℝ (b j) (u i) = 0)
    (hpos : ∀ i, 0 < inner ℝ (b i) (u i)) (a : Fin d → ℝ) :
    frameParam b u a ∈ strictLower (EuclideanSpace.basisFun (Fin d) ℝ) := by
  intro i j hij
  set T := frameMatrix b u
  have hdet : T.det = 1 := det_frameMatrix hlow hpos
  have hunit : IsUnit T.det := by rw [hdet]; exact isUnit_one
  have : Invertible T := T.invertibleOfIsUnitDet hunit
  have hinv : T⁻¹.BlockTriangular OrderDual.toDual :=
    Matrix.blockTriangular_inv_of_blockTriangular (frameMatrix_blockTriangular hlow)
  have hT0 : ∀ k j, k < j → T k j = 0 := fun k j h => frameMatrix_blockTriangular hlow h
  have hT1 : ∀ k, T k k = 1 := frameMatrix_diag hpos
  have hinv0 : ∀ k, i < k → T⁻¹ i k = 0 := fun k h => hinv h
  have hmul : T⁻¹ - 1 = T⁻¹ * (1 - T) := by
    rw [mul_sub, mul_one, Matrix.nonsing_inv_mul T hunit]
  have hentry : (T⁻¹ - 1) i j = 0 := by
    rw [hmul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge i k with hik | hki
    · rw [hinv0 k hik, zero_mul]
    · rcases (hki.trans hij).lt_or_eq with hkj | rfl
      · rw [Matrix.sub_apply, Matrix.one_apply_ne hkj.ne, hT0 k j hkj, sub_zero,
          mul_zero]
      · rw [Matrix.sub_apply, Matrix.one_apply_eq, hT1, sub_self, mul_zero]
  have hone : (1 : E d →L[ℝ] E d) = Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix _ _ ℝ) :=
    (map_one _).symm
  simp only [frameParam, EuclideanSpace.basisFun_apply]
  rw [hone, ← map_sub, Matrix.inner_toEuclideanCLM]
  simpa using hentry

/-- The perturbation tends to zero if the scaled matrix tends to the identity and the scaled
offsets tend to zero. -/
theorem tendsto_frameParam {bn un : ℕ → Fin d → E d} {an : ℕ → Fin d → ℝ}
    (hT : Tendsto (fun n => frameMatrix (bn n) (un n)) atTop (𝓝 1))
    (hc : Tendsto (fun n => frameOffset (bn n) (un n) (an n)) atTop (𝓝 0)) :
    Tendsto (fun n => frameParam (bn n) (un n) (an n)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n => (frameMatrix (bn n) (un n))⁻¹) atTop (𝓝 1) := by
    have h := continuousAt_matrix_inv (1 : Matrix (Fin d) (Fin d) ℝ) (by
      rw [Matrix.det_one, Ring.inverse_eq_inv']
      exact continuousAt_inv₀ one_ne_zero)
    simpa [Function.comp_def] using h.tendsto.comp hT
  have hcont : Continuous (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have h1 : Tendsto (fun n => Matrix.toEuclideanCLM (𝕜 := ℝ) (frameMatrix (bn n) (un n))⁻¹)
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using (hcont.tendsto 1).comp hinv
  have h2 : Tendsto (fun n => Matrix.toEuclideanCLM (𝕜 := ℝ) (frameMatrix (bn n) (un n))⁻¹
      (frameOffset (bn n) (un n) (an n))) atTop (𝓝 0) := by
    have hb : Continuous fun p : (E d →L[ℝ] E d) × E d => p.1 p.2 :=
      isBoundedBilinearMap_apply.continuous
    have h := (hb.tendsto (1, 0)).comp (h1.prodMk_nhds hc)
    simpa [Function.comp_def] using h
  have h3 := h1.sub_const 1
  rw [sub_self] at h3
  exact h3.prodMk_nhds h2

/-- **Change of coordinates.** If the normals `u` have a lower triangular matrix with positive
diagonal in the orthonormal basis `b`, then the Gaussian integral of the sign product of the
hyperplanes `⟪uᵢ, x⟫ = aᵢ` is the integral of the sign product of the coordinates against a
perturbed Gaussian density. -/
theorem integral_signProd_mul_exp_eq (hlow : ∀ i j, i < j → inner ℝ (b j) (u i) = 0)
    (hpos : ∀ i, 0 < inner ℝ (b i) (u i)) (a : Fin d → ℝ) (I : Finset (Fin d)) :
    ∫ x, signProd I u a x * Real.exp (-(1 / 2) * ‖x‖ ^ 2) =
      ∫ w, signProd I (EuclideanSpace.basisFun (Fin d) ℝ) 0 w *
        Real.exp (-(1 / 2) * ‖w + affineEval w (frameParam b u a)‖ ^ 2) := by
  set T := frameMatrix b u
  set c := frameOffset b u a
  have hdet : T.det = 1 := det_frameMatrix hlow hpos
  have hunit : IsUnit T.det := by rw [hdet]; exact isUnit_one
  let L : E d →ₗ[ℝ] E d := Matrix.toEuclideanLin T
  have hL : ∀ x, L x = Matrix.toEuclideanCLM (𝕜 := ℝ) T x := fun _ => rfl
  have hLdet : LinearMap.det L = 1 := by
    rw [← hdet]
    exact LinearMap.det_toLin (EuclideanSpace.basisFun (Fin d) ℝ).toBasis T
  have hLvol : MeasurePreserving L volume volume := by
    refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [hLdet]; exact one_ne_zero), hLdet]
    simp
  let Φ : E d → E d := fun x => L (b.repr x) - c
  have hΦ : MeasurePreserving Φ volume volume :=
    (measurePreserving_sub_right volume c).comp (hLvol.comp b.repr.measurePreserving)
  have hcoord : ∀ x i, inner ℝ (b i) (u i) * (Φ x) i = inner ℝ (u i) x - a i := fun x i => by
    have h1 : (L (b.repr x)) i = inner ℝ (u i) x / inner ℝ (u i) (b i) := by
      rw [hL, Matrix.ofLp_toEuclideanCLM, ← b.sum_inner_mul_inner (u i) x, Finset.sum_div,
        Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun (j : Fin d) _ => ?_
      rw [b.repr_apply_apply]
      change inner ℝ (u i) (b j) / inner ℝ (u i) (b i) * _ = _
      ring
    have h2 : (Φ x) i = inner ℝ (u i) x / inner ℝ (u i) (b i) - a i / inner ℝ (u i) (b i) := by
      rw [← h1]; rfl
    rw [h2, real_inner_comm (b i) (u i), ← sub_div]
    exact mul_div_cancel₀ _ (hpos i).ne'
  have hsign : ∀ x, signProd I (EuclideanSpace.basisFun (Fin d) ℝ) 0 (Φ x) = signProd I u a x :=
    fun x => Finset.prod_congr rfl fun i _ => by
      rw [← hcoord x i, sign_mul_of_pos (hpos i)]
      simp [EuclideanSpace.basisFun_apply]
  have hback : ∀ w, w + affineEval w (frameParam b u a) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) T⁻¹ (w + c) := fun w => by
    rw [affineEval_apply, map_add]
    change w + ((Matrix.toEuclideanCLM (𝕜 := ℝ) T⁻¹ w - w) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) T⁻¹ c) = _
    abel
  have hnorm : ∀ x, ‖Φ x + affineEval (Φ x) (frameParam b u a)‖ = ‖x‖ := fun x => by
    have h1 : Φ x + c = Matrix.toEuclideanCLM (𝕜 := ℝ) T (b.repr x) := sub_add_cancel _ _
    have h2 : Matrix.toEuclideanCLM (𝕜 := ℝ) T⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) T (b.repr x)) =
        b.repr x := by
      rw [← mul_apply_eq_comp, ← map_mul, Matrix.nonsing_inv_mul T hunit, map_one]
      rfl
    rw [hback, h1, h2, LinearIsometryEquiv.norm_map]
  have hmeas : Measurable fun w : E d => signProd I (EuclideanSpace.basisFun (Fin d) ℝ) 0 w *
      Real.exp (-(1 / 2) * ‖w + affineEval w (frameParam b u a)‖ ^ 2) := by
    refine (measurable_signProd _ _ _).mul (Continuous.measurable ?_)
    simp only [affineEval_apply]
    fun_prop
  rw [← hΦ.map_eq, integral_map hΦ.measurable.aemeasurable hmeas.aestronglyMeasurable, hΦ.map_eq]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [hsign, hnorm])

/-- The expansion of the integral of the sign product of the coordinates against a perturbed
Gaussian density, for a nonempty set of coordinates. -/
theorem eventually_abs_integral_signProd_sub_le (q : OrthonormalBasis (Fin d) ℝ (E d))
    {I : Finset (Fin d)} (hI : I.Nonempty) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ z : (E d →L[ℝ] E d) × E d in 𝓝 0,
      |(∫ w, signProd I q 0 w * Real.exp (-(1 / 2) * ‖w + affineEval w z‖ ^ 2)) -
        signDeriv q I z| ≤ η * ‖z‖ := by
  have h := hasFDerivAt_integral_mul_exp (H := (E d →L[ℝ] E d) × E d) (T := affineEval)
    continuous_affineEval norm_affineEval_le (measurable_signProd I q 0)
    (abs_signProd_le_one I q 0)
  have h0 : ∫ w, signProd I q 0 w * Real.exp (-(1 / 2) * ‖w‖ ^ 2) = 0 := by
    simpa using integral_signProd_mul_multilinear_eq_zero_of_lt q (n := 0) hI.card_pos
      (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E d) (1 : ℝ))
      (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [h.isLittleO.def hη] with z hz
  simp only [map_zero, add_zero, sub_zero, h0, Real.norm_eq_abs] at hz
  exact hz

end TopComb.MassPartition
