module

public import TopComb.TransformationGroups.SpecialOrthogonalOverDiskRotation
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Rotations of `ℝ³` from unit quaternions

The cross product on `ℝ³ = EuclideanSpace ℝ (Fin 3)` (`TopComb.cross3`) and the rotation
`v ↦ (a² - |w|²) v + 2 (w · v) w + 2 a (w × v)` of the unit quaternion `a + w`
(`TopComb.quatMat`, `TopComb.quatRotation`), an element of `SO(3)`.

* `TopComb.specialOrthogonal_smul_cross3`: `g (u × v) = g u × g v` for `g ∈ SO(3)`.
* `TopComb.quatRotation_smul`: the formula for the rotation, and its equivariance
  `TopComb.quatRotation_conj`.
-/

@[expose] public section

noncomputable section

open Matrix

open scoped RealInnerProductSpace

namespace TopComb

/-! ### `SO(n) ⊆ O(n)` -/

variable (n : ℕ) in
/-- The inclusion `SO(n) → O(n)`. -/
def specialToOrthogonal : specialOrthogonalGroup (Fin n) ℝ →* orthogonalGroup (Fin n) ℝ :=
  Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup

@[simp] theorem coe_specialToOrthogonal {n : ℕ} (g : specialOrthogonalGroup (Fin n) ℝ) :
    ((specialToOrthogonal n g : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = g :=
  rfl

theorem specialToOrthogonal_injective {n : ℕ} :
    Function.Injective (specialToOrthogonal n) := fun _ _ h =>
  Subtype.ext (congrArg (fun A : orthogonalGroup (Fin n) ℝ => (A : Matrix (Fin n) (Fin n) ℝ)) h)

theorem continuous_specialToOrthogonal {n : ℕ} : Continuous (specialToOrthogonal n) :=
  continuous_induced_rng.2 continuous_subtype_val

/-- **The determinant of an orthogonal matrix is `±1`.** -/
theorem det_orthogonalGroup {n : ℕ} (A : orthogonalGroup (Fin n) ℝ) :
    (A : Matrix (Fin n) (Fin n) ℝ).det = 1 ∨ (A : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have h := congrArg det ((mem_orthogonalGroup_iff _ _).1 A.2)
  rw [det_mul, det_transpose, det_one] at h
  exact mul_self_eq_one_iff.1 h

/-- An orthogonal matrix of determinant `1` as an element of `SO(n)`. -/
def toSpecialOrthogonal {n : ℕ} (A : orthogonalGroup (Fin n) ℝ)
    (h : (A : Matrix (Fin n) (Fin n) ℝ).det = 1) : specialOrthogonalGroup (Fin n) ℝ :=
  ⟨A, mem_specialOrthogonalGroup_iff.2 ⟨A.2, h⟩⟩

@[simp] theorem specialToOrthogonal_toSpecialOrthogonal {n : ℕ} (A : orthogonalGroup (Fin n) ℝ)
    (h : (A : Matrix (Fin n) (Fin n) ℝ).det = 1) :
    specialToOrthogonal n (toSpecialOrthogonal A h) = A :=
  rfl

/-! ### The cross product on `ℝ³` -/

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The cross product `u × v` on `ℝ³`. -/
def cross3 (u v : E3) : E3 :=
  WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

@[simp] theorem ofLp_cross3 (u v : E3) : (cross3 u v).ofLp = u.ofLp ⨯₃ v.ofLp :=
  rfl

theorem inner_eq_dotProduct (u v : E3) : ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, dotProduct, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial]
  ring

theorem inner_cross3_self_left (u v : E3) : ⟪u, cross3 u v⟫ = 0 := by
  rw [inner_eq_dotProduct, ofLp_cross3, dot_self_cross]

theorem inner_cross3_self_right (u v : E3) : ⟪v, cross3 u v⟫ = 0 := by
  rw [inner_eq_dotProduct, ofLp_cross3, dot_cross_self]

theorem inner_cross3_cross3 (u v : E3) :
    ⟪cross3 u v, cross3 u v⟫ = ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 := by
  simp only [inner_eq_dotProduct, ofLp_cross3, cross_apply, dotProduct, Fin.sum_univ_three]
  simp
  ring

/-- `(u × v) × w = (u · w) v - (v · w) u`. -/
theorem cross3_cross3 (u v w : E3) :
    cross3 (cross3 u v) w = ⟪u, w⟫ • v - ⟪v, w⟫ • u := by
  refine (WithLp.ofLp_injective 2) (funext fun i => ?_)
  simp only [inner_eq_dotProduct, ofLp_cross3, WithLp.ofLp_sub, WithLp.ofLp_smul]
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

theorem cross3_add_left (u v w : E3) : cross3 (u + v) w = cross3 u w + cross3 v w :=
  (WithLp.ofLp_injective 2) (by simp only [ofLp_cross3, WithLp.ofLp_add, map_add,
    LinearMap.add_apply])

theorem cross3_smul_left (c : ℝ) (u w : E3) : cross3 (c • u) w = c • cross3 u w :=
  (WithLp.ofLp_injective 2) (by simp only [ofLp_cross3, WithLp.ofLp_smul, map_smul,
    LinearMap.smul_apply])

theorem cross3_self (u : E3) : cross3 u u = 0 :=
  (WithLp.ofLp_injective 2) (by simp only [ofLp_cross3, cross_self, WithLp.ofLp_zero])

theorem continuous_cross3 : Continuous fun q : E3 × E3 => cross3 q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h : ∀ j : Fin 3, Continuous fun q : E3 × E3 => q.1.ofLp j :=
    fun j => (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
  have h' : ∀ j : Fin 3, Continuous fun q : E3 × E3 => q.2.ofLp j :=
    fun j => (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  fin_cases i <;> simp only [cross_apply] <;> simp <;> fun_prop

/-- **Cofactors and the cross product**: `A u × A v = (adj A)ᵀ (u × v)`. -/
theorem mulVec_cross (A : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    (A *ᵥ u) ⨯₃ (A *ᵥ v) = A.adjugateᵀ *ᵥ (u ⨯₃ v) := by
  ext i
  fin_cases i <;>
    simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, adjugate_fin_three] <;> ring

theorem adjugate_specialOrthogonal (g : specialOrthogonalGroup (Fin 3) ℝ) :
    (g : Matrix (Fin 3) (Fin 3) ℝ).adjugateᵀ = g := by
  obtain ⟨hg, hd⟩ := mem_specialOrthogonalGroup_iff.1 g.2
  have h1 : (g : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ = (g : Matrix (Fin 3) (Fin 3) ℝ).adjugate := by
    rw [inv_def, hd, Ring.inverse_one, one_smul]
  have h2 : (g : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ = (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
    refine inv_eq_left_inv ?_
    exact (mem_orthogonalGroup_iff' _ _).1 hg
  rw [← h1, h2, transpose_transpose]

/-- **`SO(3)` preserves the cross product.** -/
theorem specialOrthogonal_smul_cross3 (g : specialOrthogonalGroup (Fin 3) ℝ) (u v : E3) :
    specialToOrthogonal 3 g • cross3 u v =
      cross3 (specialToOrthogonal 3 g • u) (specialToOrthogonal 3 g • v) := by
  refine (WithLp.ofLp_injective 2) ?_
  rw [ofLp_orthogonalGroup_smul, ofLp_cross3, ofLp_cross3, ofLp_orthogonalGroup_smul,
    ofLp_orthogonalGroup_smul, coe_specialToOrthogonal, mulVec_cross,
    adjugate_specialOrthogonal]

/-! ### The rotation of a unit quaternion -/

/-- The matrix of `v ↦ (a² - |w|²) v + 2 (w · v) w + 2 a (w × v)`. -/
def quatMat (a : ℝ) (w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a ^ 2 + w 0 ^ 2 - w 1 ^ 2 - w 2 ^ 2, 2 * (w 0 * w 1 - a * w 2), 2 * (w 0 * w 2 + a * w 1);
    2 * (w 0 * w 1 + a * w 2), a ^ 2 - w 0 ^ 2 + w 1 ^ 2 - w 2 ^ 2, 2 * (w 1 * w 2 - a * w 0);
    2 * (w 0 * w 2 - a * w 1), 2 * (w 1 * w 2 + a * w 0), a ^ 2 - w 0 ^ 2 - w 1 ^ 2 + w 2 ^ 2]

theorem quatMat_mulVec (a : ℝ) (w v : Fin 3 → ℝ) :
    quatMat a w *ᵥ v = (a ^ 2 - w ⬝ᵥ w) • v + (2 * (w ⬝ᵥ v)) • w + (2 * a) • (w ⨯₃ v) := by
  ext i
  fin_cases i <;> simp [quatMat, mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

theorem quatMat_mul_transpose (a : ℝ) (w : Fin 3 → ℝ) :
    quatMat a w * (quatMat a w)ᵀ = (a ^ 2 + w ⬝ᵥ w) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, dotProduct, Fin.sum_univ_three, vecHead, vecTail] <;> ring

theorem det_quatMat (a : ℝ) (w : Fin 3 → ℝ) : (quatMat a w).det = (a ^ 2 + w ⬝ᵥ w) ^ 3 := by
  simp [quatMat, det_fin_three, dotProduct, Fin.sum_univ_three]
  ring

theorem quatMat_mem {a : ℝ} {w : Fin 3 → ℝ} (h : a ^ 2 + w ⬝ᵥ w = 1) :
    quatMat a w ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  refine mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
  · rw [quatMat_mul_transpose, h, one_pow, one_smul]
  · rw [det_quatMat, h, one_pow]

/-- **The rotation of the unit quaternion `a + w`**, `a² + |w|² = 1`, as an element of
`SO(3)`. -/
def quatRotation {a : ℝ} {w : E3} (h : a ^ 2 + ⟪w, w⟫ = 1) : specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨quatMat a w.ofLp, quatMat_mem (by rwa [← inner_eq_dotProduct])⟩

theorem quatRotation_smul {a : ℝ} {w : E3} (h : a ^ 2 + ⟪w, w⟫ = 1) (v : E3) :
    specialToOrthogonal 3 (quatRotation h) • v =
      (a ^ 2 - ⟪w, w⟫) • v + (2 * ⟪w, v⟫) • w + (2 * a) • cross3 w v := by
  refine (WithLp.ofLp_injective 2) ?_
  rw [ofLp_orthogonalGroup_smul, coe_specialToOrthogonal]
  change quatMat a w.ofLp *ᵥ v.ofLp = _
  rw [quatMat_mulVec, inner_eq_dotProduct, inner_eq_dotProduct]
  rfl

/-- **The rotation of `a + g w` is `g R g⁻¹`** for `g ∈ SO(3)`. -/
theorem quatRotation_conj {a : ℝ} {w : E3} (h : a ^ 2 + ⟪w, w⟫ = 1)
    (g : specialOrthogonalGroup (Fin 3) ℝ)
    (h' : a ^ 2 + ⟪specialToOrthogonal 3 g • w, specialToOrthogonal 3 g • w⟫ = 1) :
    quatRotation h' = g * quatRotation h * g⁻¹ := by
  refine specialToOrthogonal_injective (orthogonalGroup_eq_of_smul fun v => ?_)
  rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, quatRotation_smul, quatRotation_smul,
    inner_orthogonalGroup_smul, smul_add, smul_add, smul_comm _ (a ^ 2 - ⟪w, w⟫),
    smul_comm _ (2 * ⟪w, _⟫), smul_comm _ (2 * a), specialOrthogonal_smul_cross3, smul_inv_smul,
    ← inner_orthogonalGroup_smul (specialToOrthogonal 3 g) w ((specialToOrthogonal 3 g)⁻¹ • v),
    smul_inv_smul]

theorem continuous_quatMat {Z : Type*} [TopologicalSpace Z] {a : Z → ℝ} {w : Z → Fin 3 → ℝ}
    (ha : Continuous a) (hw : Continuous w) : Continuous fun z => quatMat (a z) (w z) := by
  have h : ∀ j : Fin 3, Continuous fun z => w z j := fun j => (continuous_apply j).comp hw
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [quatMat] <;> fun_prop

end TopComb
