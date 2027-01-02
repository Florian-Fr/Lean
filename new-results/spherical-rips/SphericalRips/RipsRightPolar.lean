import SphericalRips.RipsPentFrame

/-!
# Orthogonal Procrustes fitting of a configuration to a model tuple

Manuscript, proof of Proposition `prop:right` (the passage from a critical bound to bounds slightly
above it), in the form used here: a labeled tuple `x` close to a rotated copy `L ∘ w` of a fixed
spanning model tuple `w` is replaced by the *fitted copy* `U ∘ w`, where `U` is the orthogonal
polar factor of the cross operator `M = ∑ₖ xₖ wₖᵀ` (`crossMat`). This is the classical orthogonal
Procrustes fit. Its properties:

* `polarU M = M (MᵀM)^{-1/2}` is orthogonal for invertible `M` (`polarU_transpose_mul`);
* `polarU (Q M) = Q polarU M` and, for invertible `M`, `polarU (M Qᵀ) = polarU M Qᵀ` for orthogonal
  `Q` (`polarU_mul_left`, `polarU_mul_right`); `polarU A = 1` for positive definite `A`;
* hence the fitted tuple `fitTup x w` is orthogonally equivariant in `x` (`fitTup_iso_left`),
  does not change when `w` is replaced by an isometric copy (`fitTup_iso_right`), is compatible
  with relabeling (`fitTup_comp_equiv`), fixes every copy `L ∘ w` (`fitTup_model`), has the Gram
  matrix of `w` (`inner_fitTup`), and depends continuously on `x` where `M` is invertible
  (`continuousAt_fitTup`).
-/

noncomputable section

open Matrix Finset Topology Filter
open scoped MatrixOrder RealInnerProductSpace

namespace SphericalRips.Law

variable {m : ℕ}

/-! ## The polar factor -/

section Polar

/-- The orthogonal polar factor `M (MᵀM)^{-1/2}` (meaningful for invertible `M`). -/
def polarU (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  M * (CFC.sqrt (Mᵀ * M))⁻¹

theorem gram_posSemidef (M : Matrix (Fin m) (Fin m) ℝ) : (Mᵀ * M).PosSemidef := by
  have := posSemidef_conjTranspose_mul_self M
  rwa [conjTranspose_eq_transpose_of_trivial] at this

theorem sqrt_gram_posSemidef (M : Matrix (Fin m) (Fin m) ℝ) :
    (CFC.sqrt (Mᵀ * M)).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

theorem sqrt_mul_sqrt_gram (M : Matrix (Fin m) (Fin m) ℝ) :
    CFC.sqrt (Mᵀ * M) * CFC.sqrt (Mᵀ * M) = Mᵀ * M :=
  CFC.sqrt_mul_sqrt_self _ (gram_posSemidef M).nonneg

theorem det_sqrt_gram_ne_zero {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.det ≠ 0) :
    (CFC.sqrt (Mᵀ * M)).det ≠ 0 := by
  intro h
  have h2 := congrArg det (sqrt_mul_sqrt_gram M)
  rw [det_mul, h, zero_mul, det_mul, det_transpose] at h2
  exact hM (mul_self_eq_zero.mp h2.symm)

theorem sqrt_gram_transpose (M : Matrix (Fin m) (Fin m) ℝ) :
    (CFC.sqrt (Mᵀ * M))ᵀ = CFC.sqrt (Mᵀ * M) := by
  have h := (sqrt_gram_posSemidef M).isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h

/-- Conjugating a positive semidefinite matrix by an orthogonal matrix conjugates its square
root. -/
theorem sqrt_conj {Q B : Matrix (Fin m) (Fin m) ℝ} (hQ : Qᵀ * Q = 1) (hB : B.PosSemidef) :
    CFC.sqrt (Q * B * Qᵀ) = Q * CFC.sqrt B * Qᵀ := by
  set R := CFC.sqrt B
  have hRp : R.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hpsd : (Q * R * Qᵀ).PosSemidef := by
    have := hRp.mul_mul_conjTranspose_same Q
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hB' : (Q * B * Qᵀ).PosSemidef := by
    have := hB.mul_mul_conjTranspose_same Q
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  refine (CFC.sqrt_eq_iff _ _ hB'.nonneg hpsd.nonneg).mpr ?_
  have hRR : R * R = B := CFC.sqrt_mul_sqrt_self _ hB.nonneg
  change Q * R * Qᵀ * (Q * R * Qᵀ) = Q * B * Qᵀ
  rw [← hRR]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul]

theorem inv_conj {Q R : Matrix (Fin m) (Fin m) ℝ} (hQ : Qᵀ * Q = 1) (hR : R.det ≠ 0) :
    (Q * R * Qᵀ)⁻¹ = Q * R⁻¹ * Qᵀ := by
  have hu : _root_.IsUnit R.det := isUnit_iff_ne_zero.mpr hR
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  refine inv_eq_right_inv ?_
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul, ← Matrix.mul_assoc R, mul_nonsing_inv _ hu,
    Matrix.one_mul, hQ']

/-- `polarU (Q M) = Q polarU M` for orthogonal `Q`. -/
theorem polarU_mul_left {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Qᵀ * Q = 1)
    (M : Matrix (Fin m) (Fin m) ℝ) : polarU (Q * M) = Q * polarU M := by
  have : (Q * M)ᵀ * (Q * M) = Mᵀ * M := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]
  rw [polarU, polarU, this, Matrix.mul_assoc]

/-- `polarU (M Qᵀ) = polarU M Qᵀ` for orthogonal `Q` and invertible `M`. -/
theorem polarU_mul_right {Q M : Matrix (Fin m) (Fin m) ℝ} (hQ : Qᵀ * Q = 1) (hM : M.det ≠ 0) :
    polarU (M * Qᵀ) = polarU M * Qᵀ := by
  have hg : (M * Qᵀ)ᵀ * (M * Qᵀ) = Q * (Mᵀ * M) * Qᵀ := by
    rw [transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
  rw [polarU, polarU, hg, sqrt_conj hQ (gram_posSemidef M), inv_conj hQ (det_sqrt_gram_ne_zero hM)]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul]

/-- The polar factor of a positive semidefinite invertible matrix is the identity. -/
theorem polarU_of_posSemidef {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) (hd : A.det ≠ 0) :
    polarU A = 1 := by
  have hAt : Aᵀ = A := by
    have h := hA.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hAA : (A * A).PosSemidef := by
    have := gram_posSemidef A
    rwa [hAt] at this
  have hs : CFC.sqrt (A * A) = A := (CFC.sqrt_eq_iff _ _ hAA.nonneg hA.nonneg).mpr rfl
  rw [polarU, hAt, hs, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]

/-- The polar factor of an invertible matrix is orthogonal. -/
theorem polarU_transpose_mul {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.det ≠ 0) :
    (polarU M)ᵀ * polarU M = 1 := by
  set R := CFC.sqrt (Mᵀ * M)
  have hu : _root_.IsUnit R.det := isUnit_iff_ne_zero.mpr (det_sqrt_gram_ne_zero hM)
  have hRt : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, sqrt_gram_transpose]
  have hRR : R * R = Mᵀ * M := sqrt_mul_sqrt_gram M
  calc (polarU M)ᵀ * polarU M = R⁻¹ * ((Mᵀ * M) * R⁻¹) := by
        rw [polarU, transpose_mul, hRt]; simp only [Matrix.mul_assoc]; rfl
    _ = 1 := by
        rw [← hRR, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one, nonsing_inv_mul _ hu]

theorem continuousAt_polarU {M₀ : Matrix (Fin m) (Fin m) ℝ} (hM : M₀.det ≠ 0) :
    ContinuousAt polarU M₀ := by
  have hsq : Continuous fun M : Matrix (Fin m) (Fin m) ℝ => CFC.sqrt (Mᵀ * M) :=
    continuousOn_sqrt.comp_continuous (continuous_id.matrix_transpose.matrix_mul continuous_id)
      fun M => gram_posSemidef M
  have hinv : ContinuousAt Ring.inverse (CFC.sqrt (M₀ᵀ * M₀)).det := by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (det_sqrt_gram_ne_zero hM)
  have h1 : ContinuousAt (fun M : Matrix (Fin m) (Fin m) ℝ => (CFC.sqrt (Mᵀ * M))⁻¹) M₀ :=
    (continuousAt_matrix_inv _ hinv).comp (x := M₀) hsq.continuousAt
  exact (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (x := M₀)
    (f := fun M : Matrix (Fin m) (Fin m) ℝ => (M, (CFC.sqrt (Mᵀ * M))⁻¹))
    (continuousAt_id.prodMk h1)

end Polar

/-! ## The cross operator and the fitted tuple -/

section Fit

variable {κ : Type*} [Fintype κ]

/-- The cross operator `∑ₖ xₖ wₖᵀ`. -/
def crossMat (x w : κ → Eu m) : Matrix (Fin m) (Fin m) ℝ := (rowMat x)ᵀ * rowMat w

/-- **The fitted copy** `U ∘ w` of the model `w`, `U` the polar factor of the cross operator. -/
def fitTup (x w : κ → Eu m) (k : κ) : Eu m :=
  WithLp.toLp 2 (polarU (crossMat x w) *ᵥ (w k).ofLp)

theorem crossMat_self (w : κ → Eu m) : crossMat w w = frameMat w := rfl

theorem crossMat_iso_left (L : Eu m →ₗᵢ[ℝ] Eu m) (x w : κ → Eu m) :
    crossMat (fun k => L (x k)) w = isoMat L * crossMat x w := by
  rw [crossMat, rowMat_iso, transpose_mul, transpose_transpose, crossMat, Matrix.mul_assoc]

theorem crossMat_iso_right (L : Eu m →ₗᵢ[ℝ] Eu m) (x w : κ → Eu m) :
    crossMat x (fun k => L (w k)) = crossMat x w * (isoMat L)ᵀ := by
  rw [crossMat, rowMat_iso, crossMat, Matrix.mul_assoc]

theorem crossMat_comp_equiv {κ' : Type*} [Fintype κ'] (x w : κ → Eu m) (σ : κ' ≃ κ) :
    crossMat (x ∘ σ) (w ∘ σ) = crossMat x w := by
  ext i j
  simp only [crossMat, rowMat, Matrix.mul_apply, transpose_apply, of_apply, Function.comp_apply]
  exact Equiv.sum_comp σ (fun k => x k i * w k j)

theorem continuous_crossMat (w : κ → Eu m) : Continuous fun x : κ → Eu m => crossMat x w :=
  continuous_rowMat.matrix_transpose.matrix_mul continuous_const

theorem det_crossMat_model (L : Eu m →ₗᵢ[ℝ] Eu m) {w : κ → Eu m} (hw : Spans w) :
    (crossMat (fun k => L (w k)) w).det ≠ 0 := by
  rw [crossMat_iso_left, crossMat_self, det_mul]
  refine mul_ne_zero ?_ (det_frameMat_ne_zero hw)
  intro h
  have := congrArg det (isoMat_transpose_mul L)
  rw [det_mul, det_transpose, h, mul_zero, det_one] at this
  exact zero_ne_one this

/-- Orthogonal equivariance of the fit in the configuration. -/
theorem fitTup_iso_left (L : Eu m →ₗᵢ[ℝ] Eu m) (x w : κ → Eu m) (k : κ) :
    fitTup (fun k => L (x k)) w k = L (fitTup x w k) := by
  refine vec_injective ?_
  change polarU (crossMat (fun k => L (x k)) w) *ᵥ (w k).ofLp =
    (L (WithLp.toLp 2 (polarU (crossMat x w) *ᵥ (w k).ofLp))).ofLp
  rw [← isoMat_mulVec, crossMat_iso_left, polarU_mul_left (isoMat_transpose_mul L),
    mulVec_mulVec]

/-- The fit does not depend on replacing the model by an isometric copy. -/
theorem fitTup_iso_right (L : Eu m →ₗᵢ[ℝ] Eu m) {x w : κ → Eu m}
    (hM : (crossMat x w).det ≠ 0) (k : κ) :
    fitTup x (fun k => L (w k)) k = fitTup x w k := by
  refine vec_injective ?_
  change polarU (crossMat x fun k => L (w k)) *ᵥ (L (w k)).ofLp =
    polarU (crossMat x w) *ᵥ (w k).ofLp
  rw [← isoMat_mulVec, crossMat_iso_right, polarU_mul_right (isoMat_transpose_mul L) hM,
    mulVec_mulVec, Matrix.mul_assoc, isoMat_transpose_mul, Matrix.mul_one]

theorem fitTup_comp_equiv {κ' : Type*} [Fintype κ'] (x w : κ → Eu m) (σ : κ' ≃ κ) :
    fitTup (x ∘ σ) (w ∘ σ) = fitTup x w ∘ σ := by
  funext k
  simp only [fitTup, crossMat_comp_equiv, Function.comp_apply]

/-- A copy of the model is its own fit. -/
theorem fitTup_model (L : Eu m →ₗᵢ[ℝ] Eu m) {w : κ → Eu m} (hw : Spans w) :
    fitTup (fun k => L (w k)) w = fun k => L (w k) := by
  funext k
  rw [fitTup_iso_left]
  congr 1
  refine vec_injective ?_
  change polarU (crossMat w w) *ᵥ (w k).ofLp = (w k).ofLp
  rw [crossMat_self, polarU_of_posSemidef (frameMat_posSemidef w) (det_frameMat_ne_zero hw),
    one_mulVec]

/-- The fitted tuple has the Gram matrix of the model. -/
theorem inner_fitTup {x w : κ → Eu m} (hM : (crossMat x w).det ≠ 0) (k l : κ) :
    ⟪fitTup x w k, fitTup x w l⟫ = ⟪w k, w l⟫ := by
  have h : ∀ a b : Eu m, ⟪a, b⟫ = a.ofLp ⬝ᵥ b.ofLp := fun a b => by
    rw [inner_eq_sum, dotProduct]
  rw [h, h]
  change (polarU (crossMat x w) *ᵥ (w k).ofLp) ⬝ᵥ (polarU (crossMat x w) *ᵥ (w l).ofLp) = _
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    polarU_transpose_mul hM, one_mulVec, dotProduct_comm]

theorem continuousAt_fitTup {x₀ w : κ → Eu m} (hM : (crossMat x₀ w).det ≠ 0) :
    ContinuousAt (fun x : κ → Eu m => fitTup x w) x₀ := by
  refine continuousAt_pi.mpr fun k => ?_
  have hp : ContinuousAt (fun x : κ → Eu m => polarU (crossMat x w)) x₀ :=
    ContinuousAt.comp (f := fun x : κ → Eu m => crossMat x w) (g := polarU)
      (continuousAt_polarU hM) (continuous_crossMat w).continuousAt
  have hmv : Continuous fun q : Matrix (Fin m) (Fin m) ℝ × (Fin m → ℝ) => q.1 *ᵥ q.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  have h1 : ContinuousAt (fun x : κ → Eu m => polarU (crossMat x w) *ᵥ (w k).ofLp) x₀ :=
    hmv.continuousAt.comp (x := x₀)
      (f := fun x : κ → Eu m => (polarU (crossMat x w), (w k).ofLp))
      (hp.prodMk continuousAt_const)
  exact (PiLp.continuous_toLp 2 _).continuousAt.comp h1

theorem isOpen_det_crossMat_ne_zero (w : κ → Eu m) :
    IsOpen {x : κ → Eu m | (crossMat x w).det ≠ 0} :=
  isOpen_ne_fun ((continuous_id.matrix_det).comp (continuous_crossMat w)) continuous_const

end Fit

end SphericalRips.Law
