module

public import TopComb.GroupTheory.RotationGroup.FiniteClassification
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# The tetrahedral and the octahedral group

The symmetric group `S(4)` permutes the four vectors `(1, 1, 1)`, `(1, -1, -1)`, `(-1, 1, -1)`,
`(-1, -1, 1)`, and this defines an orthogonal representation of dimension three. After
multiplication with the determinant we obtain an injective homomorphism `symmetricFour` from `S(4)`
to `SO(3)`. By the classification of the finite rotation groups its image is conjugate to the
octahedral group, and the image of `A(4)` is conjugate to the tetrahedral group.

* `nonempty_tetrahedral_mulEquiv`: the tetrahedral group is isomorphic to `A(4)`;
* `nonempty_octahedral_mulEquiv`: the octahedral group is isomorphic to `S(4)`.
-/

@[expose] public section

noncomputable section

open Matrix Equiv
open scoped Pointwise

namespace TopComb.RotationGroup

/-- The four vectors `(1, 1, 1)`, `(1, -1, -1)`, `(-1, 1, -1)`, `(-1, -1, 1)`: the vertices of a
regular tetrahedron with center zero. -/
def diagonalVector : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

lemma diagonalVector_dotProduct (i j : Fin 4) :
    diagonalVector i ⬝ᵥ diagonalVector j = if i = j then 3 else -1 := by
  fin_cases i <;> fin_cases j <;>
    simp [diagonalVector, dotProduct, Fin.sum_univ_three] <;> norm_num

lemma sum_diagonalVector : ∑ k, diagonalVector k = 0 := by
  ext i
  fin_cases i <;> simp [diagonalVector, Fin.sum_univ_four]

lemma sum_vecMulVec_diagonalVector :
    ∑ k, vecMulVec (diagonalVector k) (diagonalVector k) = (4 : ℝ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalVector, Matrix.sum_apply, Fin.sum_univ_four, vecMulVec_apply] <;> norm_num

lemma ext_diagonalVector {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ k, A *ᵥ diagonalVector k = B *ᵥ diagonalVector k) : A = B := by
  have key (C : Matrix (Fin 3) (Fin 3) ℝ) :
      (4 : ℝ) • C = ∑ k, vecMulVec (C *ᵥ diagonalVector k) (diagonalVector k) := by
    simp_rw [← mul_vecMulVec, ← Matrix.mul_sum, sum_vecMulVec_diagonalVector, Matrix.mul_smul,
      Matrix.mul_one]
  have h1 : (4 : ℝ) • A = (4 : ℝ) • B := by rw [key, key]; simp_rw [h]
  exact smul_right_injective _ (by norm_num : (4 : ℝ) ≠ 0) h1

/-- The orthogonal matrix which permutes the four vectors `diagonalVector`. -/
def permMatrixThree (σ : Perm (Fin 4)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (4⁻¹ : ℝ) • ∑ k, vecMulVec (diagonalVector (σ k)) (diagonalVector k)

lemma permMatrixThree_mulVec (σ : Perm (Fin 4)) (j : Fin 4) :
    permMatrixThree σ *ᵥ diagonalVector j = diagonalVector (σ j) := by
  have h1 : ∑ k, (diagonalVector k ⬝ᵥ diagonalVector j) • diagonalVector (σ k) =
      (4 : ℝ) • diagonalVector (σ j) := by
    have h2 (k : Fin 4) : (diagonalVector k ⬝ᵥ diagonalVector j) • diagonalVector (σ k) =
        (if k = j then (4 : ℝ) • diagonalVector (σ k) else 0) - diagonalVector (σ k) := by
      rw [diagonalVector_dotProduct]
      split_ifs
      · rw [← sub_eq_zero]
        module
      · module
    simp_rw [h2]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ diagonalVector, sum_diagonalVector, sub_zero,
      Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)]
  rw [permMatrixThree, smul_mulVec, Matrix.sum_mulVec]
  simp_rw [vecMulVec_mulVec, op_smul_eq_smul]
  rw [h1, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

lemma permMatrixThree_mul (σ τ : Perm (Fin 4)) :
    permMatrixThree (σ * τ) = permMatrixThree σ * permMatrixThree τ :=
  ext_diagonalVector fun k => by
    rw [← mulVec_mulVec, permMatrixThree_mulVec, permMatrixThree_mulVec, permMatrixThree_mulVec,
      Perm.mul_apply]

lemma permMatrixThree_one : permMatrixThree 1 = 1 :=
  ext_diagonalVector fun k => by rw [permMatrixThree_mulVec, Matrix.one_mulVec, Perm.one_apply]

lemma permMatrixThree_transpose (σ : Perm (Fin 4)) :
    (permMatrixThree σ)ᵀ = permMatrixThree σ⁻¹ := by
  rw [permMatrixThree, permMatrixThree, transpose_smul, transpose_sum]
  simp_rw [transpose_vecMulVec]
  rw [← Equiv.sum_comp σ⁻¹]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [← Perm.mul_apply, mul_inv_cancel,
    Perm.one_apply])

lemma permMatrixThree_mul_transpose (σ : Perm (Fin 4)) :
    permMatrixThree σ * (permMatrixThree σ)ᵀ = 1 := by
  rw [permMatrixThree_transpose, ← permMatrixThree_mul, mul_inv_cancel, permMatrixThree_one]

lemma det_permMatrixThree (σ : Perm (Fin 4)) :
    (permMatrixThree σ).det * (permMatrixThree σ).det = 1 := by
  have h := congrArg Matrix.det (permMatrixThree_mul_transpose σ)
  rwa [det_mul, det_transpose, det_one] at h

/-- The homomorphism from the symmetric group `S(4)` to `SO(3)`. -/
def symmetricFour : Perm (Fin 4) →* SO3 where
  toFun σ := ⟨(permMatrixThree σ).det • permMatrixThree σ, by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [transpose_smul, smul_mul_smul_comm, det_permMatrixThree, permMatrixThree_mul_transpose,
        one_smul]
    · rw [det_smul, Fintype.card_fin]
      linear_combination ((permMatrixThree σ).det * (permMatrixThree σ).det + 1) *
        det_permMatrixThree σ⟩
  map_one' := Subtype.ext (by
    change (permMatrixThree 1).det • permMatrixThree 1 = 1
    rw [permMatrixThree_one, det_one, one_smul])
  map_mul' σ τ := Subtype.ext (by
    change _ = ((permMatrixThree σ).det • permMatrixThree σ) *
      ((permMatrixThree τ).det • permMatrixThree τ)
    simp only [permMatrixThree_mul, det_mul, smul_mul_smul_comm])

lemma symmetricFour_mulVec (σ : Perm (Fin 4)) (j : Fin 4) : (symmetricFour σ).1 *ᵥ
    diagonalVector j = (permMatrixThree σ).det • diagonalVector (σ j) := by
  change ((permMatrixThree σ).det • permMatrixThree σ) *ᵥ _ = _
  rw [smul_mulVec, permMatrixThree_mulVec]

lemma symmetricFour_injective : Function.Injective symmetricFour := by
  refine (injective_iff_map_eq_one _).mpr fun σ hσ => Equiv.ext fun j => ?_
  have h1 := symmetricFour_mulVec σ j
  rw [hσ, one_mulVec] at h1
  have h2 := congrArg (fun v => diagonalVector (σ j) ⬝ᵥ v) h1
  simp only [dotProduct_smul, diagonalVector_dotProduct, smul_eq_mul, ite_true] at h2
  by_contra hne
  rw [ite_eq_right (show σ j ≠ j from hne)] at h2
  have h3 := det_permMatrixThree σ
  have h4 : (permMatrixThree σ).det = -(1 / 3) := by linarith
  rw [h4] at h3
  norm_num at h3

lemma not_squaresCommute_alternatingGroup_four : ¬ SquaresCommute (alternatingGroup (Fin 4)) :=
  fun h => by
    have h1 := congrArg Subtype.val (h
      ⟨swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.mpr (by decide)⟩
      ⟨swap 0 1 * swap 1 3, Perm.mem_alternatingGroup.mpr (by decide)⟩).eq
    exact absurd h1 (by decide)

lemma not_squaresCommute_perm_four : ¬ SquaresCommute (Perm (Fin 4)) := fun h =>
  not_squaresCommute_alternatingGroup_four
    (h.of_injective (alternatingGroup (Fin 4)).subtype Subtype.val_injective)

lemma natCard_perm_four : Nat.card (Perm (Fin 4)) = 24 := by
  rw [Nat.card_perm, Nat.card_fin]
  rfl

lemma natCard_alternatingGroup_four : Nat.card (alternatingGroup (Fin 4)) = 12 := by
  have h := two_mul_nat_card_alternatingGroup (α := Fin 4)
  rw [natCard_perm_four] at h
  lia

/-- The image of `S(4)` in `SO(3)` is conjugate to the octahedral group. -/
theorem exists_conj_range_symmetricFour :
    ∃ g : SO3, MulAut.conj g • symmetricFour.range = octahedralRotations := by
  let e := MonoidHom.ofInjective symmetricFour_injective
  have hc : Nat.card symmetricFour.range = 24 := by
    rw [← natCard_perm_four]
    exact Nat.card_congr e.symm.toEquiv
  have hs : ¬ SquaresCommute symmetricFour.range := fun h =>
    not_squaresCommute_perm_four (h.of_injective e.toMonoidHom e.injective)
  rcases polyhedral_cases hs with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · rw [hc] at h
    norm_num at h
  · exact h
  · rw [hc] at h
    norm_num at h

/-- The image of `A(4)` in `SO(3)` is conjugate to the tetrahedral group. -/
theorem exists_conj_map_alternatingGroup_four :
    ∃ g : SO3, MulAut.conj g • (alternatingGroup (Fin 4)).map symmetricFour =
      tetrahedralRotations := by
  let e := (alternatingGroup (Fin 4)).equivMapOfInjective _ symmetricFour_injective
  have hc : Nat.card ((alternatingGroup (Fin 4)).map symmetricFour) = 12 := by
    rw [← natCard_alternatingGroup_four]
    exact Nat.card_congr e.symm.toEquiv
  have hfin := finite_of_natCard_eq (by norm_num) hc
  have hs : ¬ SquaresCommute ((alternatingGroup (Fin 4)).map symmetricFour) := fun h =>
    not_squaresCommute_alternatingGroup_four (h.of_injective e.toMonoidHom e.injective)
  rcases polyhedral_cases hs with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · rw [hc] at h
    norm_num at h
  · rw [hc] at h
    norm_num at h

/-- **The octahedral group is isomorphic to the symmetric group `S(4)`.** -/
theorem nonempty_octahedral_mulEquiv : Nonempty (octahedralRotations ≃* Perm (Fin 4)) := by
  obtain ⟨g, hg⟩ := exists_conj_range_symmetricFour
  rw [← hg]
  exact ⟨((MonoidHom.ofInjective symmetricFour_injective).trans
    (Subgroup.equivSMul (MulAut.conj g) _)).symm⟩

/-- **The tetrahedral group is isomorphic to the alternating group `A(4)`.** -/
theorem nonempty_tetrahedral_mulEquiv :
    Nonempty (tetrahedralRotations ≃* alternatingGroup (Fin 4)) := by
  obtain ⟨g, hg⟩ := exists_conj_map_alternatingGroup_four
  rw [← hg]
  exact ⟨(((alternatingGroup (Fin 4)).equivMapOfInjective _ symmetricFour_injective).trans
    (Subgroup.equivSMul (MulAut.conj g) _)).symm⟩

/-- The octahedral group has order `24`. -/
theorem card_octahedralRotations : Nat.card octahedralRotations = 24 := by
  rw [Nat.card_congr nonempty_octahedral_mulEquiv.some.toEquiv, natCard_perm_four]

/-- The tetrahedral group has order `12`. -/
theorem card_tetrahedralRotations : Nat.card tetrahedralRotations = 12 := by
  rw [Nat.card_congr nonempty_tetrahedral_mulEquiv.some.toEquiv, natCard_alternatingGroup_four]

instance finite_octahedralRotations : Finite octahedralRotations :=
  finite_of_natCard_eq (by norm_num) card_octahedralRotations

instance finite_tetrahedralRotations : Finite tetrahedralRotations :=
  finite_of_natCard_eq (by norm_num) card_tetrahedralRotations

lemma not_squaresCommute_octahedral : ¬ SquaresCommute octahedralRotations := fun h =>
  not_squaresCommute_perm_four (h.of_injective nonempty_octahedral_mulEquiv.some.symm.toMonoidHom
    nonempty_octahedral_mulEquiv.some.symm.injective)

lemma not_squaresCommute_tetrahedral : ¬ SquaresCommute tetrahedralRotations := fun h =>
  not_squaresCommute_alternatingGroup_four (h.of_injective
    nonempty_tetrahedral_mulEquiv.some.symm.toMonoidHom
    nonempty_tetrahedral_mulEquiv.some.symm.injective)

/-- The tetrahedral group is conjugate to a subgroup of the octahedral group. -/
theorem exists_conj_tetrahedral_le :
    ∃ g : SO3, MulAut.conj g • tetrahedralRotations ≤ octahedralRotations := by
  obtain ⟨g, hg⟩ := exists_conj_range_symmetricFour
  obtain ⟨g', hg'⟩ := exists_conj_map_alternatingGroup_four
  refine ⟨g * g'⁻¹, ?_⟩
  rw [← conj_smul_conj_smul, conj_inv_smul_eq hg', ← hg,
    Subgroup.pointwise_smul_le_pointwise_smul_iff]
  exact Subgroup.map_le_range _ _

end TopComb.RotationGroup
