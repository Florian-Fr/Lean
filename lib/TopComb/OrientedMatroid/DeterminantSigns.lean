module

public import TopComb.OrientedMatroid.UnderlyingMatroid
public import TopComb.Arrangement.ChirotopeCovectors
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# The oriented matroid of vectors in `ℝ ^ r` and the signs of determinants

The oriented matroid of a spanning configuration in `ℝ ^ r` is determined by the signs of the
determinants. Conversely, the oriented matroid determines which determinants are zero, and in rank
three it determines the signs of the determinants with two common entries up to one common sign.

## Main definitions

* `TopComb.det₃ u v w`: the determinant of three vectors of `ℝ ^ 3` as a polynomial.

## Main results

* `TopComb.OrientedMatroid.ofVectors_eq_of_chirotope_eq`: **configurations with the same signs of
  determinants have the same oriented matroid**.
* `TopComb.OrientedMatroid.det_eq_zero_iff_of_ofVectors_eq`: the zero determinants.
* `TopComb.OrientedMatroid.exists_sign_det₃`: the signs of the determinants on a line.

## References

* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
-/

@[expose] public section

open Module Set

namespace TopComb

variable {ι : Type*}

/-- The determinant of the matrix with the rows `u`, `v`, `w`, as a polynomial. -/
def det₃ {R : Type*} [CommRing R] (u v w : Fin 3 → R) : R :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

theorem det_of_eq_det₃ {R : Type*} [CommRing R] (v : ι → Fin 3 → R) (t : Fin 3 → ι) :
    Matrix.det (Matrix.of fun i => v (t i)) = det₃ (v (t 0)) (v (t 1)) (v (t 2)) := by
  rw [Matrix.det_fin_three, det₃]
  simp only [Matrix.of_apply]
  ring

theorem det₃_smul {R : Type*} [CommRing R] (a b c : R) (u v w : Fin 3 → R) :
    det₃ (a • u) (b • v) (c • w) = a * b * c * det₃ u v w := by
  simp only [det₃, Pi.smul_apply, smul_eq_mul]
  ring

/-- The determinant of the images under a linear map. -/
theorem det₃_map {R : Type*} [CommRing R] (L : (Fin 3 → R) →ₗ[R] Fin 3 → R) (u v w : Fin 3 → R) :
    det₃ (L u) (L v) (L w) = LinearMap.det L * det₃ u v w := by
  have key : ∀ x : Fin 3 → Fin 3 → R,
      det₃ (x 0) (x 1) (x 2) = Matrix.det (Matrix.of x) := fun x => (det_of_eq_det₃ x id).symm
  have h := key ![u, v, w]
  have h' := key fun i => L (![u, v, w] i)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h h'
  rw [h, h', ← LinearMap.det_toMatrix', ← Matrix.det_transpose (Matrix.of ![u, v, w]),
    ← Matrix.det_mul, ← Matrix.det_transpose]
  congr 1
  ext i j
  rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply,
    ← Matrix.toLin'_toMatrix' L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    LinearMap.toMatrix'_toLin']
  rfl

/-- The linear functional `w ↦ det (u, v, w)`. -/
def detForm (u v : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun w := det₃ u v w
  map_add' w w' := by simp only [det₃, Pi.add_apply]; ring
  map_smul' c w := by simp only [det₃, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
theorem detForm_apply (u v w : Fin 3 → ℝ) : detForm u v w = det₃ u v w := rfl

theorem linearIndependent_of_det₃_ne_zero {u v w : Fin 3 → ℝ} (h : det₃ u v w ≠ 0) :
    LinearIndependent ℝ ![u, v, w] := by
  have h1 := det_of_eq_det₃ ![u, v, w] id
  exact Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of ![u, v, w])
    (by rw [show Matrix.of ![u, v, w] = Matrix.of fun i => ![u, v, w] (id i) from rfl, h1]; exact h)

/-- A functional that is zero on `u` and `v` is a multiple of the determinant. -/
theorem exists_eq_mul_det₃ {u v : Fin 3 → ℝ} {w₀ : Fin 3 → ℝ} (h0 : det₃ u v w₀ ≠ 0)
    (φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (hu : φ u = 0) (hv : φ v = 0) :
    ∃ c : ℝ, ∀ w, φ w = c * det₃ u v w := by
  refine ⟨φ w₀ / det₃ u v w₀, fun w => ?_⟩
  let b := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_of_det₃_ne_zero h0)
    (by simp)
  have h : φ = (φ w₀ / det₃ u v w₀) • detForm u v := by
    refine b.ext fun i => ?_
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, hu, LinearMap.smul_apply, detForm_apply,
        smul_eq_mul, det₃]
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hv, LinearMap.smul_apply,
        detForm_apply, smul_eq_mul, det₃]
      ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val, LinearMap.smul_apply, detForm_apply,
        smul_eq_mul]
      rw [div_mul_cancel₀ _ h0]
  exact LinearMap.congr_fun h w

namespace OrientedMatroid

variable [Finite ι]

/-- **The signs of the determinants determine the oriented matroid** of a spanning configuration. -/
theorem ofVectors_eq_of_chirotope_eq {r : ℕ} {v w : ι → Fin r → ℝ}
    (hv : Submodule.span ℝ (range v) = ⊤) (hw : Submodule.span ℝ (range w) = ⊤)
    (h : chirotope v = chirotope w) : ofVectors ℝ v = ofVectors ℝ w :=
  OrientedMatroid.ext (Set.ext fun X => by
    rw [mem_covectors_ofVectors_iff_isCovector, mem_covectors_ofVectors_iff_isCovector]
    exact ⟨IsCovector.of_chirotope_eq hv h, IsCovector.of_chirotope_eq hw h.symm⟩)

theorem det_ne_zero_of_ofVectors_eq {r : ℕ} {v w : ι → Fin r → ℝ}
    (h : ofVectors ℝ v = ofVectors ℝ w) {t : Fin r → ι}
    (ht : Matrix.det (Matrix.of fun i => v (t i)) ≠ 0) :
    Matrix.det (Matrix.of fun i => w (t i)) ≠ 0 := by
  have h1 : LinearIndependent ℝ (v ∘ t) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of fun i => v (t i)) ht
  have hinj : Function.Injective t := h1.injective.of_comp
  have h2 : LinearIndependent ℝ (w ∘ t) := by
    rw [← linearIndepOn_range_iff hinj, ← indep_toMatroid_ofVectors, ← h,
      indep_toMatroid_ofVectors, linearIndepOn_range_iff hinj]
    exact h1
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    ((Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of fun i => w (t i))).1 h2)).ne_zero

/-- **The oriented matroid determines the bases**, here in terms of determinants. -/
theorem det_eq_zero_iff_of_ofVectors_eq {r : ℕ} {v w : ι → Fin r → ℝ}
    (h : ofVectors ℝ v = ofVectors ℝ w) (t : Fin r → ι) :
    Matrix.det (Matrix.of fun i => v (t i)) = 0 ↔ Matrix.det (Matrix.of fun i => w (t i)) = 0 :=
  not_iff_not.1 ⟨det_ne_zero_of_ofVectors_eq h, det_ne_zero_of_ofVectors_eq h.symm⟩

theorem det₃_eq_zero_iff_of_ofVectors_eq {v w : ι → Fin 3 → ℝ}
    (h : ofVectors ℝ v = ofVectors ℝ w) (i j k : ι) :
    det₃ (v i) (v j) (v k) = 0 ↔ det₃ (w i) (w j) (w k) = 0 := by
  have := det_eq_zero_iff_of_ofVectors_eq h ![i, j, k]
  rwa [det_of_eq_det₃, det_of_eq_det₃] at this

/-- **The signs on a line**: for two configurations in `ℝ ^ 3` with the same oriented matroid, the
signs of the determinants with two common entries agree up to one sign. -/
theorem exists_sign_det₃ {v w : ι → Fin 3 → ℝ} (h : ofVectors ℝ v = ofVectors ℝ w) {i j k : ι}
    (hk : det₃ (w i) (w j) (w k) ≠ 0) :
    ∃ ε : SignType, ∀ l, SignType.sign (det₃ (v i) (v j) (v l)) =
      ε * SignType.sign (det₃ (w i) (w j) (w l)) := by
  have h1 : (fun l => SignType.sign (det₃ (v i) (v j) (v l))) ∈ (ofVectors ℝ v).covectors :=
    mem_covectors_ofVectors.2 ⟨detForm (v i) (v j), fun l => rfl⟩
  rw [h, mem_covectors_ofVectors] at h1
  obtain ⟨φ, hφ⟩ := h1
  have h2 : ∀ l, det₃ (v i) (v j) (v l) = 0 → φ (w l) = 0 := fun l hl =>
    sign_eq_zero_iff.1 ((hφ l).trans (by rw [hl, sign_zero]))
  obtain ⟨c, hc⟩ := exists_eq_mul_det₃ hk φ (h2 i (by simp only [det₃]; ring))
    (h2 j (by simp only [det₃]; ring))
  exact ⟨SignType.sign c, fun l => by rw [← hφ, hc, sign_mul]⟩

end OrientedMatroid

end TopComb
