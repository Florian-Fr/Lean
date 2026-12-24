module

public import TauCeti.Topology.Algebra.Quaternion.Unitary
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The groups Sp(1) = SU(2) and SO(2) = U(1)

T. tom Dieck, *Transformation Groups*, I(2.4). The compact symplectic group `Sp(n)` consists of the
unitary `2n × 2n` matrices `A` with `Aᵗ J A = J`. For `n = 1` this is the special unitary group
(`TopComb.mem_compactSymplecticGroup_one_iff`), because `Aᵗ J A = det(A) J` for every `2 × 2`
matrix. Together with TauCeti's isomorphism of the unit quaternions with `SU(2)` this gives
`Sp(1) ≅ SU(2) ≅ S³`. The rotation group `SO(2)` is isomorphic to the circle group
(`TopComb.circleSpecialOrthogonalEquiv`), as is `U(1)`
(TauCeti's `Matrix.UnitaryGroup.detCircleEquivOfUnique`).
-/

@[expose] public section

open Matrix

namespace TopComb

section Symplectic

/-- The compact symplectic group `Sp(n)`: the unitary `2n × 2n` matrices `A` with `Aᵗ J A = J`. -/
def compactSymplecticGroup (n : ℕ) : Subgroup (unitaryGroup (Fin n ⊕ Fin n) ℂ) where
  carrier := {A | A.1ᵀ * J (Fin n) ℂ * A.1 = J (Fin n) ℂ}
  mul_mem' {A B} hA hB := by
    have hA' : A.1ᵀ * J (Fin n) ℂ * A.1 = J (Fin n) ℂ := hA
    have hB' : B.1ᵀ * J (Fin n) ℂ * B.1 = J (Fin n) ℂ := hB
    change (A.1 * B.1)ᵀ * J (Fin n) ℂ * (A.1 * B.1) = J (Fin n) ℂ
    calc (A.1 * B.1)ᵀ * J (Fin n) ℂ * (A.1 * B.1)
        = B.1ᵀ * (A.1ᵀ * J (Fin n) ℂ * A.1) * B.1 := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = J (Fin n) ℂ := by rw [hA', hB']
  one_mem' := by simp
  inv_mem' {A} hA := by
    have hA' : A.1ᵀ * J (Fin n) ℂ * A.1 = J (Fin n) ℂ := hA
    have h1 : A.1 * (A⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
    have h2 : (A⁻¹).1ᵀ * A.1ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    change (A⁻¹).1ᵀ * J (Fin n) ℂ * (A⁻¹).1 = J (Fin n) ℂ
    calc (A⁻¹).1ᵀ * J (Fin n) ℂ * (A⁻¹).1
        = (A⁻¹).1ᵀ * (A.1ᵀ * J (Fin n) ℂ * A.1) * (A⁻¹).1 := by rw [hA']
      _ = ((A⁻¹).1ᵀ * A.1ᵀ) * J (Fin n) ℂ * (A.1 * (A⁻¹).1) := by simp only [Matrix.mul_assoc]
      _ = J (Fin n) ℂ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

/-- A unitary matrix `A` lies in `Sp(n)` exactly if `Aᵀ J A = J`. -/
theorem mem_compactSymplecticGroup_iff {n : ℕ} {A : unitaryGroup (Fin n ⊕ Fin n) ℂ} :
    A ∈ compactSymplecticGroup n ↔ A.1ᵀ * J (Fin n) ℂ * A.1 = J (Fin n) ℂ :=
  Iff.rfl

/-- For a `2 × 2` matrix `A` one has `Aᵗ J A = det(A) J`. -/
theorem transpose_mul_J_mul_eq_det_smul {R : Type*} [CommRing R]
    (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) :
    Aᵀ * J (Fin 1) R * A = A.det • J (Fin 1) R := by
  have hd : A.det = A (.inl 0) (.inl 0) * A (.inr 0) (.inr 0) -
      A (.inl 0) (.inr 0) * A (.inr 0) (.inl 0) := by
    rw [← det_submatrix_equiv_self finSumFinEquiv.symm A, det_fin_two]
    rfl
  rw [hd]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks] <;> ring

/-- **`Sp(1) = SU(2)`**: a unitary `2 × 2` matrix is symplectic exactly if its determinant is
one. -/
theorem mem_compactSymplecticGroup_one_iff {A : unitaryGroup (Fin 1 ⊕ Fin 1) ℂ} :
    A ∈ compactSymplecticGroup 1 ↔ A.1.det = 1 := by
  rw [mem_compactSymplecticGroup_iff, transpose_mul_J_mul_eq_det_smul]
  constructor
  · intro h
    have := congrFun (congrFun h (.inr 0)) (.inl 0)
    simpa [J] using this
  · intro h
    rw [h, one_smul]

/-- `Sp(1)` and `SU(2)` are isomorphic topological groups, by renaming the two coordinates. -/
noncomputable def compactSymplecticOneEquiv :
    compactSymplecticGroup 1 ≃ₜ* specialUnitaryGroup (Fin 2) ℂ where
  toFun A := ⟨reindexAlgEquiv ℂ ℂ finSumFinEquiv A.1.1, by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · have h := mem_unitaryGroup_iff.1 A.1.2
      have h' := congrArg (reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := 1) (n := 1))) h
      rw [map_mul, map_one] at h'
      exact h'
    · rw [coe_reindexAlgEquiv, det_reindex_self]
      exact mem_compactSymplecticGroup_one_iff.1 A.2⟩
  invFun B := ⟨⟨reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := 1) (n := 1)).symm B.1, by
    rw [mem_unitaryGroup_iff]
    have h := mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 B.2).1
    have h' := congrArg (reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := 1) (n := 1)).symm) h
    rw [map_mul, map_one] at h'
    exact h'⟩, by
    rw [mem_compactSymplecticGroup_one_iff]
    change (reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := 1) (n := 1)).symm B.1).det = 1
    rw [coe_reindexAlgEquiv, det_reindex_self]
    exact (mem_specialUnitaryGroup_iff.1 B.2).2⟩
  left_inv A := by
    refine Subtype.ext (Subtype.ext ?_)
    ext i j
    simp
  right_inv B := by
    refine Subtype.ext ?_
    ext i j
    simp
  map_mul' A B := Subtype.ext (map_mul (reindexAlgEquiv ℂ ℂ finSumFinEquiv) _ _)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_subtype_val).matrix_submatrix _ _
  continuous_invFun := by
    exact Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_subtype_val.matrix_submatrix _ _) _) _

end Symplectic

section Rotation

/-- The rotation matrix with entries `(re z, -im z; im z, re z)` of a point `z` of the circle. -/
def circleRotationMatrix (z : Circle) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re]

/-- The rotation matrix of a complex number of absolute value one lies in `SO(2)`. -/
theorem circleRotationMatrix_mem (z : Circle) :
    circleRotationMatrix z ∈ specialOrthogonalGroup (Fin 2) ℝ := by
  have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  rw [circleRotationMatrix, of_mem_specialOrthogonalGroup_fin_two_iff]
  exact ⟨rfl, rfl, by nlinarith⟩

/-- **The circle group is `SO(2)`**: the isomorphism of topological groups that sends
`z = a + b i` to the rotation with matrix `(a, -b; b, a)`. -/
noncomputable def circleSpecialOrthogonalEquiv :
    Circle ≃ₜ* specialOrthogonalGroup (Fin 2) ℝ where
  toFun z := ⟨circleRotationMatrix z, circleRotationMatrix_mem z⟩
  invFun A := ⟨⟨A.1 0 0, A.1 1 0⟩, by
    obtain ⟨-, h2, h3⟩ := mem_specialOrthogonalGroup_fin_two_iff.1 A.2
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_mk]
    rw [h2] at h3
    linarith⟩
  left_inv z := Circle.ext (Complex.ext rfl rfl)
  right_inv A := by
    obtain ⟨h1, h2, h3⟩ := mem_specialOrthogonalGroup_fin_two_iff.1 A.2
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j
    exacts [rfl, h2.symm, rfl, h1]
  map_mul' z w := by
    refine Subtype.ext ?_
    change circleRotationMatrix (z * w) = circleRotationMatrix z * circleRotationMatrix w
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circleRotationMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    have hr : Continuous fun z : Circle => (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have hi : Continuous fun z : Circle => (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    fin_cases i <;> fin_cases j
    exacts [hr, hi.neg, hi, hr]
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_subtype_val.matrix_elem 0 0).prodMk (continuous_subtype_val.matrix_elem 1 0))

/-- The isomorphism `U(1) ≅ SO(2)` sends `x + i y` to the matrix with rows `(x, -y)`, `(y, x)`. -/
theorem coe_circleSpecialOrthogonalEquiv (z : Circle) :
    (circleSpecialOrthogonalEquiv z : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] :=
  rfl

end Rotation

end TopComb
