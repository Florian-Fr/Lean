module

public import TopComb.BorelCech.CircleExamples.OrbitRestriction
public import TopComb.BorelCech.CircleExamples.WeightSpheres

/-!
# The circle acting on `SU(3)` by conjugation

The circle `U(1) ⊆ U(3)` of the matrices `diag(z, 1, 1)` acts on `SU(3)` by conjugation (Bredon,
*Introduction to Compact Transformation Groups*, Exercise VII.14, p. 430).

* `BorelCech.circleConj_free`: the action is semifree.
* `BorelCech.conjFixedMap`, `BorelCech.conjFixedHomeomorph`: the fixed point set `F` is homeomorphic
  to `S¹ × S³`; the point `(l, q)` corresponds to `diag(l, l⁻¹, 1) · diag(1, B_q)`, where `B_q` is
  the matrix of the unit quaternion `q`.
* `BorelCech.bijective_toFibre_specialUnitary`: `Ȟ³_G(SU(3); ℤ) → Ȟ³(SU(3); ℤ) ≅ ℤ` is bijective.
* `BorelCech.exists_generators_specialUnitary`: for a generator `α` of `Ȟ³_G(SU(3); ℤ)` there are
  generators `u ∈ Ȟ¹(F; ℤ)` and `v ∈ Ȟ³(F; ℤ)` with `j^*(α) = 1 ⊗ v + t ⊗ u`.

**Proof of the last statement.** `Ȟ³(SU(3); ℤ) → Ȟ³(S³; ℤ)` is bijective for the subgroup of the
matrices `diag(1, B)` and for the subgroup of the matrices `diag(B, 1)`. The circle acts trivially
on the first subgroup, which is `1 × S³ ⊆ F`, and this gives `v`. On the second subgroup it acts by
`z (a + b j) = a + z b j`. Its fixed point set `S¹ × 1` is a circle, and the class of the sphere
restricts to `t ⊗ u` with a generator `u`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech Quaternion Matrix

namespace TopComb.BorelCech

section Action

/-- The diagonal entries of the matrix `diag(z, 1, 1)`. -/
def conjWeight (z : Circle) : Fin 3 → ℂ := ![(z : ℂ), 1, 1]

theorem conjWeight_mul_star (z : Circle) (i : Fin 3) :
    conjWeight z i * star (conjWeight z i) = 1 := by
  have h : (z : ℂ) * star (z : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  fin_cases i
  · exact h
  · simp [conjWeight]
  · simp [conjWeight]

theorem conjWeight_mul (z z' : Circle) (i : Fin 3) :
    conjWeight (z * z') i = conjWeight z i * conjWeight z' i := by
  fin_cases i <;> simp [conjWeight]

/-- The matrix `diag(z, 1, 1) A diag(z, 1, 1)⁻¹` lies in `SU(3)`. -/
theorem conj_mem (z : Circle) (A : specialUnitaryGroup (Fin 3) ℂ) :
    diagonal (conjWeight z) * A.1 * diagonal (star (conjWeight z)) ∈
      specialUnitaryGroup (Fin 3) ℂ := by
  have h₁ : diagonal (conjWeight z) * diagonal (star (conjWeight z)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => conjWeight_mul_star z i)
  have h₂ : diagonal (star (conjWeight z)) * diagonal (conjWeight z) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => (mul_comm _ _).trans (conjWeight_mul_star z i))
  have hu : diagonal (conjWeight z) ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose]
    exact h₁
  have hu' : diagonal (star (conjWeight z)) ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, star_star]
    exact h₂
  refine mem_specialUnitaryGroup_iff.2 ⟨mul_mem (mul_mem hu A.2.1) hu', ?_⟩
  rw [det_mul, det_mul, (mem_specialUnitaryGroup_iff.1 A.2).2, mul_one, ← det_mul, h₁, det_one]

/-- **The action of the circle on `SU(3)` by conjugation** with the matrices `diag(z, 1, 1)`
(Bredon, *Introduction to Compact Transformation Groups*, Exercise VII.14, p. 430). -/
@[reducible] def circleConjAction : MulAction Circle (specialUnitaryGroup (Fin 3) ℂ) where
  smul z A := ⟨diagonal (conjWeight z) * A.1 * diagonal (star (conjWeight z)), conj_mem z A⟩
  one_smul A := by
    have h : conjWeight 1 = 1 := by
      funext i
      fin_cases i <;> simp [conjWeight]
    refine Subtype.ext ?_
    change diagonal (conjWeight 1) * A.1 * diagonal (star (conjWeight 1)) = A.1
    rw [h, star_one, show diagonal (1 : Fin 3 → ℂ) = 1 from diagonal_one, one_mul, mul_one]
  mul_smul z z' A := by
    refine Subtype.ext ?_
    change diagonal (conjWeight (z * z')) * A.1 * diagonal (star (conjWeight (z * z'))) =
      diagonal (conjWeight z) * (diagonal (conjWeight z') * A.1 * diagonal (star (conjWeight z'))) *
        diagonal (star (conjWeight z))
    ext i j
    simp only [mul_diagonal, diagonal_mul, Pi.star_apply, conjWeight_mul, star_mul]
    ring

attribute [local instance] circleConjAction

/-- The entries of the conjugate matrix. -/
theorem circleConj_apply (z : Circle) (A : specialUnitaryGroup (Fin 3) ℂ) (i j : Fin 3) :
    (z • A).1 i j = conjWeight z i * A.1 i j * star (conjWeight z j) := by
  change (diagonal (conjWeight z) * A.1 * diagonal (star (conjWeight z))) i j = _
  rw [mul_diagonal, diagonal_mul]
  rfl

theorem continuousSMul_circleConj : ContinuousSMul Circle (specialUnitaryGroup (Fin 3) ℂ) := by
  have h : Continuous conjWeight := continuous_pi fun i => by
    fin_cases i
    · exact continuous_subtype_val
    · exact continuous_const
    · exact continuous_const
  refine ⟨Continuous.subtype_mk ?_ _⟩
  exact ((h.comp continuous_fst).matrix_diagonal.mul
    (continuous_subtype_val.comp continuous_snd)).mul
      (h.comp continuous_fst).star.matrix_diagonal

/-- A matrix that is fixed by one element `z ≠ 1` has the form `diag(d, B)`. -/
theorem block_of_smul_eq {z : Circle} (hz : z ≠ 1) {A : specialUnitaryGroup (Fin 3) ℂ}
    (h : z • A = A) : ∀ j : Fin 3, j ≠ 0 → A.1 0 j = 0 ∧ A.1 j 0 = 0 := by
  have hz' : (z : ℂ) - 1 ≠ 0 := sub_ne_zero.2 fun h => hz (Circle.ext h)
  have hz'' : star (z : ℂ) - 1 ≠ 0 := fun h => hz' (by
    have := congrArg star h
    rwa [star_sub, star_star, star_one, star_zero] at this)
  have key : ∀ i j, conjWeight z i * A.1 i j * star (conjWeight z j) = A.1 i j := fun i j =>
    (circleConj_apply z A i j).symm.trans (by rw [h])
  have h1 : conjWeight z 0 = z := rfl
  have h2 : ∀ j : Fin 3, j ≠ 0 → conjWeight z j = 1 := fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · rfl
    · rfl
  intro j hj
  have k₁ := key 0 j
  have k₂ := key j 0
  rw [h1, h2 j hj, star_one, mul_one] at k₁
  rw [h1, h2 j hj, one_mul] at k₂
  exact ⟨(mul_eq_zero.1 (by linear_combination k₁ : ((z : ℂ) - 1) * A.1 0 j = 0)).resolve_left hz',
    (mul_eq_zero.1 (by linear_combination k₂ : (star (z : ℂ) - 1) * A.1 j 0 = 0)).resolve_left
      hz''⟩

/-- The matrices `diag(d, B)` are fixed. -/
theorem smul_eq_of_block (z : Circle) {A : specialUnitaryGroup (Fin 3) ℂ}
    (h : ∀ j : Fin 3, j ≠ 0 → A.1 0 j = 0 ∧ A.1 j 0 = 0) : z • A = A := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  rw [circleConj_apply]
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · subst hi hj
      linear_combination A.1 0 0 * conjWeight_mul_star z 0
    · subst hi
      rw [(h j hj).1, mul_zero, zero_mul]
  · by_cases hj : j = 0
    · subst hj
      rw [(h i hi).2, mul_zero, zero_mul]
    · have h2 : ∀ j : Fin 3, j ≠ 0 → conjWeight z j = 1 := fun j hj => by
        fin_cases j
        · exact absurd rfl hj
        · rfl
        · rfl
      rw [h2 i hi, h2 j hj, star_one, one_mul, mul_one]

/-- **The action is semifree**: a matrix that is fixed by one element `z ≠ 1` is fixed by the
circle. -/
theorem circleConj_free (z : Circle) (A : specialUnitaryGroup (Fin 3) ℂ)
    (hA : A ∉ fixedPoints Circle (specialUnitaryGroup (Fin 3) ℂ)) (h : z • A = A) : z = 1 := by
  by_contra hz
  exact hA fun w => smul_eq_of_block w (block_of_smul_eq hz h)

end Action

section Subgroups

/-- **The matrix** `diag(1, B)` of a unit quaternion `q = a + b j`, `B = (a, b; −b̄, ā)`. -/
theorem coe_quaternionBlock (q : unitary ℍ[ℝ]) : (quaternionBlock q).1 =
    !![1, 0, 0;
      0, ((q : ℍ[ℝ]).re : ℂ) + (q : ℍ[ℝ]).imI * Complex.I,
        ((q : ℍ[ℝ]).imJ : ℂ) + (q : ℍ[ℝ]).imK * Complex.I;
      0, -((q : ℍ[ℝ]).imJ : ℂ) + (q : ℍ[ℝ]).imK * Complex.I,
        ((q : ℍ[ℝ]).re : ℂ) - (q : ℍ[ℝ]).imI * Complex.I] := by
  let B := Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup q
  have h : (quaternionBlock q).1 = reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 B.1) :=
    (coe_specialUnitaryBlock B).trans
      (UnitaryGroup.coe_fromBlocksOne ℂ 1 (⟨B.1, B.2.1⟩ : unitaryGroup (Fin 2) ℂ))
  have hB : B.1 = toComplexMatrix (q : ℍ[ℝ]) :=
    (congrArg Subtype.val (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup_apply q)).trans
      (Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply q)
  rw [h, hB, toComplexMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The simultaneous permutation of the rows and columns of a matrix in `SU(3)`. -/
def permuteEntries (σ : Equiv.Perm (Fin 3)) :
    specialUnitaryGroup (Fin 3) ℂ ≃ₜ specialUnitaryGroup (Fin 3) ℂ :=
  have h : ∀ (σ : Equiv.Perm (Fin 3)) (A : specialUnitaryGroup (Fin 3) ℂ),
      A.1.submatrix σ σ ∈ specialUnitaryGroup (Fin 3) ℂ := fun σ A => by
    refine mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩
    · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix,
        submatrix_mul_equiv, ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 A.2.1,
        submatrix_one_equiv]
    · rw [det_submatrix_equiv_self]
      exact (mem_specialUnitaryGroup_iff.1 A.2).2
  { toFun := fun A => ⟨A.1.submatrix σ σ, h σ A⟩
    invFun := fun A => ⟨A.1.submatrix σ.symm σ.symm, h σ.symm A⟩
    left_inv := fun A => Subtype.ext (by simp)
    right_inv := fun A => Subtype.ext (by simp)
    continuous_toFun := (continuous_subtype_val.matrix_submatrix σ σ).subtype_mk _
    continuous_invFun := (continuous_subtype_val.matrix_submatrix σ.symm σ.symm).subtype_mk _ }

/-- **The matrix** `diag(B, 1)` of a unit quaternion `q = a + b j`, `B = (a, b; −b̄, ā)`. -/
def upperBlock (q : unitary ℍ[ℝ]) : specialUnitaryGroup (Fin 3) ℂ :=
  permuteEntries (finRotate 3) (quaternionBlock q)

theorem coe_upperBlock (q : unitary ℍ[ℝ]) : (upperBlock q).1 =
    !![((q : ℍ[ℝ]).re : ℂ) + (q : ℍ[ℝ]).imI * Complex.I,
        ((q : ℍ[ℝ]).imJ : ℂ) + (q : ℍ[ℝ]).imK * Complex.I, 0;
      -((q : ℍ[ℝ]).imJ : ℂ) + (q : ℍ[ℝ]).imK * Complex.I,
        ((q : ℍ[ℝ]).re : ℂ) - (q : ℍ[ℝ]).imI * Complex.I, 0;
      0, 0, 1] := by
  change (quaternionBlock q).1.submatrix (finRotate 3) (finRotate 3) = _
  rw [coe_quaternionBlock]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The matrix `diag(l, l̄, 1)`. -/
theorem coe_upperBlock_circle (l : Circle) :
    (upperBlock (circleQuaternion l)).1 = diagonal ![(l : ℂ), star (l : ℂ), 1] := by
  rw [coe_upperBlock]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_circleQuaternion, Complex.ext_iff]

theorem upperBlock_mul (q q' : unitary ℍ[ℝ]) :
    upperBlock (q * q') = upperBlock q * upperBlock q' := Subtype.ext (by
  have h := congrArg (fun A : specialUnitaryGroup (Fin 3) ℂ =>
    A.1.submatrix (finRotate 3) (finRotate 3)) (map_mul quaternionBlock q q')
  exact h.trans (submatrix_mul_equiv _ _ _ _ _).symm)

theorem upperBlock_one : upperBlock 1 = 1 := Subtype.ext (by
  have h := congrArg (fun A : specialUnitaryGroup (Fin 3) ℂ =>
    A.1.submatrix (finRotate 3) (finRotate 3)) (map_one quaternionBlock)
  exact h.trans (submatrix_one_equiv _))

theorem continuous_upperBlock : Continuous upperBlock :=
  (permuteEntries (finRotate 3)).continuous.comp continuous_quaternionBlock

/-- The restriction `Ȟ³(SU(3); ℤ) → Ȟ³(SU(2); ℤ)` to the matrices `diag(B, 1)` is bijective. -/
theorem bijective_groupMap_upperBlock :
    Function.Bijective (groupMap (R := ℤ) continuous_upperBlock 3) := by
  refine (congrArg Function.Bijective (funext fun y => ?_)).mp
    (bijective_groupMap_quaternionBlock.comp
      (bijective_groupMap_homeomorph (R := ℤ) (permuteEntries (finRotate 3)) 3))
  exact groupMap_groupMap _ (permuteEntries (finRotate 3)).continuous _ (fun _ => rfl) y

end Subgroups

section FixedSet

attribute [local instance] circleConjAction

/-- **The equivariant inclusion of the sphere of weight** `1` as the subgroup of the matrices
`diag(B, 1)`. -/
def upperSphere : C(WeightSphere 1, specialUnitaryGroup (Fin 3) ℂ) :=
  ⟨fun q => upperBlock q.val, continuous_upperBlock.comp WeightSphere.continuous_val⟩

theorem upperSphere_smul (z : Circle) (q : WeightSphere 1) :
    upperSphere (z • q) = z • upperSphere q := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  rw [circleConj_apply]
  change (upperBlock (z • q).val).1 i j = conjWeight z i * (upperBlock q.val).1 i j * _
  rw [coe_upperBlock, coe_upperBlock, WeightSphere.val_smul, pow_one]
  by_cases h : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h
    exact (by linear_combination -(((q.val : ℍ[ℝ]).re : ℂ) + (q.val : ℍ[ℝ]).imI * Complex.I) *
      conjWeight_mul_star z 0 : (((q.val : ℍ[ℝ]).re : ℂ) + (q.val : ℍ[ℝ]).imI * Complex.I) =
        conjWeight z 0 * (((q.val : ℍ[ℝ]).re : ℂ) + (q.val : ℍ[ℝ]).imI * Complex.I) *
          star (conjWeight z 0))
  fin_cases i <;> fin_cases j <;> first
    | exact absurd ⟨rfl, rfl⟩ h
    | (simp [turn, conjWeight, Complex.ext_iff]; done)
    | (simp [turn, conjWeight, Complex.ext_iff]; constructor <;> ring)

/-- **The parametrization** `(l, q) ↦ diag(l, l⁻¹, 1) · diag(1, B_q)` of the fixed point set. -/
def conjFixedMap : C(TrivialSpace (Circle × unitary ℍ[ℝ]), specialUnitaryGroup (Fin 3) ℂ) :=
  ⟨fun p : Circle × unitary ℍ[ℝ] => upperBlock (circleQuaternion p.1) * quaternionBlock p.2,
    ((continuous_upperBlock.comp (continuous_circleQuaternion.comp continuous_fst)).mul
      (continuous_quaternionBlock.comp continuous_snd) :)⟩

theorem conjFixedMap_apply (l : Circle) (q : unitary ℍ[ℝ]) :
    conjFixedMap (l, q) = upperBlock (circleQuaternion l) * quaternionBlock q := rfl

theorem conjFixedMap_block (p : TrivialSpace (Circle × unitary ℍ[ℝ])) :
    ∀ j : Fin 3, j ≠ 0 → (conjFixedMap p).1 0 j = 0 ∧ (conjFixedMap p).1 j 0 = 0 := by
  intro j hj
  have h : (conjFixedMap p).1 = (upperBlock (circleQuaternion p.1)).1 * (quaternionBlock p.2).1 :=
    rfl
  rw [h, coe_upperBlock_circle, coe_quaternionBlock, diagonal_mul, diagonal_mul]
  fin_cases j
  · exact absurd rfl hj
  · constructor <;> simp
  · constructor <;> simp

theorem conjFixedMap_smul (z : Circle) (p : TrivialSpace (Circle × unitary ℍ[ℝ])) :
    conjFixedMap (z • p) = z • conjFixedMap p :=
  (smul_eq_of_block z (conjFixedMap_block p)).symm

/-- The entry in the first row and column determines the first coordinate. -/
theorem conjFixedMap_zero (p : TrivialSpace (Circle × unitary ℍ[ℝ])) :
    (conjFixedMap p).1 0 0 = (p.1 : ℂ) := by
  have h : (conjFixedMap p).1 = (upperBlock (circleQuaternion p.1)).1 * (quaternionBlock p.2).1 :=
    rfl
  rw [h, coe_upperBlock_circle, coe_quaternionBlock, diagonal_mul]
  simp

theorem injective_conjFixedMap : Function.Injective conjFixedMap := by
  rintro ⟨l, q⟩ ⟨l', q'⟩ h
  have hl : l = l' := Circle.ext (by
    have := congrArg (fun A : specialUnitaryGroup (Fin 3) ℂ => A.1 0 0) h
    exact (conjFixedMap_zero (l, q)).symm.trans (this.trans (conjFixedMap_zero (l', q'))))
  subst hl
  have hq : q = q' := injective_quaternionBlock (mul_left_cancel h)
  rw [hq]

/-- **The fixed point set** of the action consists of the matrices
`diag(l, l⁻¹, 1) · diag(1, B_q)`. -/
theorem range_conjFixedMap :
    range conjFixedMap = fixedPoints Circle (specialUnitaryGroup (Fin 3) ℂ) := by
  refine Subset.antisymm ?_ fun A hA => ?_
  · rintro _ ⟨p, rfl⟩ z
    exact smul_eq_of_block z (conjFixedMap_block p)
  · obtain ⟨z, hz⟩ : ∃ z : Circle, z ≠ 1 := ⟨-1, fun h => by
      have := congrArg (fun w : Circle => (w : ℂ).re) h
      norm_num at this⟩
    have hb := block_of_smul_eq hz (hA z)
    -- the first entry has absolute value one
    have hd : A.1 0 0 * star (A.1 0 0) = 1 := by
      have := congrFun (congrFun (mem_unitaryGroup_iff.1 A.2.1) 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_three, (hb 1 (by decide)).1,
        (hb 2 (by decide)).1, zero_mul,
        zero_mul, add_zero, add_zero, one_apply_eq] at this
      exact this
    let l : Circle := ⟨A.1 0 0, mem_sphere_zero_iff_norm.2 (by
      rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_one, Complex.ofReal_inj] at hd
      rw [Complex.norm_def, hd, Real.sqrt_one])⟩
    let B : specialUnitaryGroup (Fin 3) ℂ := upperBlock (circleQuaternion l⁻¹) * A
    have hB : ∃ C, specialUnitaryBlock C = B := by
      refine (mem_range_specialUnitaryBlock B).2 (funext fun i => ?_)
      rw [mulVec_single_one]
      have h : B.1 = (upperBlock (circleQuaternion l⁻¹)).1 * A.1 := rfl
      change B.1 i 0 = _
      rw [h, coe_upperBlock_circle, diagonal_mul]
      have h3 : ((l⁻¹ : Circle) : ℂ) * A.1 0 0 = 1 :=
        (Circle.coe_mul l⁻¹ l).symm.trans (by rw [inv_mul_cancel, Circle.coe_one])
      by_cases hi : i = 0
      · subst hi
        rw [Pi.single_eq_same]
        exact h3
      · rw [(hb i hi).2, mul_zero, Pi.single_eq_of_ne hi]
    obtain ⟨C, hC⟩ := hB
    refine ⟨(l, Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm C), ?_⟩
    rw [conjFixedMap_apply]
    have h₁ : quaternionBlock (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm C) =
        specialUnitaryBlock C := congrArg specialUnitaryBlock
      (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.apply_symm_apply C)
    rw [h₁, hC]
    change upperBlock _ * (upperBlock _ * A) = A
    rw [← mul_assoc]
    rw [← upperBlock_mul, ← map_mul, mul_inv_cancel, map_one, upperBlock_one, one_mul]

/-- **The fixed point set** is homeomorphic to `S¹ × S³`. -/
def conjFixedHomeomorph :
    Circle × unitary ℍ[ℝ] ≃ₜ fixedPoints Circle (specialUnitaryGroup (Fin 3) ℂ) :=
  (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective conjFixedMap injective_conjFixedMap)
    (conjFixedMap.continuous.subtype_mk _)).trans (Homeomorph.setCongr range_conjFixedMap)

end FixedSet

section Cohomology

section Groups

attribute [local instance] quaternionBlockAction

/-- `Ȟⁿ(SU(3); ℤ) = 0` for `n ≠ 0, 3, 5, 8`, and `Ȟ⁰(SU(3); ℤ)` is generated by `1`. -/
theorem cohomology_specialUnitary_three :
    (∀ n, ¬(n = 0 ∨ n = 3 ∨ n = 5 ∨ n = 8) →
      Subsingleton (Cech.CohomologyGroup ℤ (specialUnitaryGroup (Fin 3) ℂ) n)) ∧
    Function.Surjective (LinearMap.toSpanSingleton ℤ
      (Cech.CohomologyGroup ℤ (specialUnitaryGroup (Fin 3) ℂ) 0)
        (Cech.one PUnit.{1} (specialUnitaryGroup (Fin 3) ℂ) ℤ)) ∧
    Nonempty (Cech.CohomologyGroup ℤ (specialUnitaryGroup (Fin 3) ℂ) 3 ≃ₗ[ℤ] ℤ) := by
  have := continuousSMul_quaternionBlock
  have hG := cohomology_of_quaternion_action quaternionBlock_free blockOrbitHomeomorph
    (Smith.fieldCoeff.{0, 0} ℤ)
  exact ⟨fun n => (hG n).2,
    (bijective_smul_one (((hG 0).1 (Or.inl rfl)).some.trans ULift.moduleEquiv)).2,
    ⟨((hG 3).1 (Or.inr (Or.inl rfl))).some.trans ULift.moduleEquiv⟩⟩

end Groups

attribute [local instance] circleConjAction

/-- **The restriction** `Ȟ³_G(SU(3); ℤ) → Ȟ³(SU(3); ℤ)` **to the fibre is bijective.** -/
theorem bijective_toFibre_specialUnitary :
    Function.Bijective (toFibre (R := ℤ) (X := specialUnitaryGroup (Fin 3) ℂ) 3) := by
  have := continuousSMul_circleConj
  obtain ⟨h₁, h₂, -⟩ := cohomology_specialUnitary_three
  have hx : (1 : specialUnitaryGroup (Fin 3) ℂ) ∈ fixedPoints Circle _ :=
    fun z => smul_eq_of_block z fun j hj => ⟨one_apply_ne hj.symm, one_apply_ne hj⟩
  exact ⟨injective_toFibre_of_odd (by decide) fun j hj ho => h₁ j (by
      rcases ho with ⟨k, rfl⟩
      omega),
    surjective_toFibre_of_odd hx h₂ (by decide) fun j h0 hj _ => h₁ j (by omega)⟩

/-- **The restriction to** `S¹ × 1 ⊆ F`: it is the restriction of the class of the sphere of the
matrices `diag(B, 1)` to its fixed circle. -/
theorem pull_circleSlice (α : CircleGroup ℤ (specialUnitaryGroup (Fin 3) ℂ) 3) :
    pull (TrivialSpace.map circleSlice) (TrivialSpace.map_smul circleSlice) 3
        (pull conjFixedMap conjFixedMap_smul 3 α) =
      pull (WeightSphere.inclCircle 1) WeightSphere.inclCircle_smul 3
        (pull upperSphere upperSphere_smul 3 α) := by
  let l : C(TrivialSpace Circle, specialUnitaryGroup (Fin 3) ℂ) :=
    upperSphere.comp (WeightSphere.inclCircle 1)
  have hl : ∀ (z : Circle) a, l (z • a) = z • l a := fun z a => by
    change upperSphere (WeightSphere.inclCircle 1 (z • a)) = _
    rw [WeightSphere.inclCircle_smul, upperSphere_smul]
    rfl
  rw [pull_pull _ _ _ _ l hl (fun a => ?_), pull_pull _ _ _ _ l hl (fun _ => rfl)]
  change upperBlock (circleQuaternion a) * quaternionBlock 1 = upperBlock (circleQuaternion a)
  rw [map_one, mul_one]

theorem continuous_conjFixedMap : Continuous fun p : Circle × unitary ℍ[ℝ] => conjFixedMap p :=
  conjFixedMap.continuous

/-- **The coefficient of** `1`: the class `a ∈ Ȟ³(SU(3); ℤ)` restricts to `pr₂^*(b)` on `S¹ × S³`,
where `b` is the restriction of `a` to the subgroup of the matrices `diag(1, B)`. -/
theorem groupMap_conjFixedMap (a : Cech.CohomologyGroup ℤ (specialUnitaryGroup (Fin 3) ℂ) 3) :
    groupMap (R := ℤ) continuous_conjFixedMap 3 a = groupMap (R := ℤ) continuous_snd 3
      (groupMap (R := ℤ) continuous_quaternionBlock 3 a) := by
  obtain ⟨b, hb⟩ := (IsRoundSphere.bijective_snd one_ne_zero three_ne_zero
    WeightSphere.isRoundSphere_circle WeightSphere.isRoundSphere_unitary three_ne_zero
      (by decide : 3 < 1 + 3) (by decide)).2 (groupMap (R := ℤ) continuous_conjFixedMap 3 a)
  rw [← hb]
  refine congrArg (groupMap (R := ℤ) continuous_snd 3) ?_
  have h₁ := groupMap_slice_right (R := ℤ) (1 : Circle) three_ne_zero 0 b
  rw [map_zero, zero_add, hb] at h₁
  rw [← h₁]
  exact groupMap_groupMap _ continuous_conjFixedMap continuous_quaternionBlock (fun q => by
    change upperBlock (circleQuaternion 1) * quaternionBlock q = _
    rw [map_one, upperBlock_one, one_mul]) _

/-- **The restriction to the fixed point set** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise VII.14, p. 430): there are isomorphisms `u : Ȟ³(SU(3); ℤ) ≅ Ȟ¹(S¹ × S³; ℤ)` and
`v : Ȟ³(SU(3); ℤ) ≅ Ȟ³(S¹ × S³; ℤ)` such that `j^*(α) = 1 ⊗ v(a) + t ⊗ u(a)` for every class
`α ∈ Ȟ³_G(SU(3); ℤ)` with the restriction `a ∈ Ȟ³(SU(3); ℤ)` to the fibre. -/
theorem exists_equiv_specialUnitary :
    ∃ (u : Cech.CohomologyGroup ℤ (specialUnitaryGroup (Fin 3) ℂ) 3 ≃ₗ[ℤ]
        Cech.CohomologyGroup ℤ (Circle × unitary ℍ[ℝ]) 1)
      (v : Cech.CohomologyGroup ℤ (specialUnitaryGroup (Fin 3) ℂ) 3 ≃ₗ[ℤ]
        Cech.CohomologyGroup ℤ (Circle × unitary ℍ[ℝ]) 3),
      ∀ α : CircleGroup ℤ (specialUnitaryGroup (Fin 3) ℂ) 3,
        pull conjFixedMap conjFixedMap_smul 3 α =
          TrivialSpace.oneTensor 3 (v (toFibre 3 α)) +
            tMul rfl (TrivialSpace.oneTensor 1 (u (toFibre 3 α))) := by
  have hC := WeightSphere.isRoundSphere_circle
  have hS := WeightSphere.isRoundSphere_unitary
  obtain ⟨δ, hδ⟩ := WeightSphere.exists_equiv
  have b₁ := IsRoundSphere.bijective_fst one_ne_zero three_ne_zero hC hS one_ne_zero
    (by decide : 1 < 1 + 3) (by decide)
  have b₂ := IsRoundSphere.bijective_snd one_ne_zero three_ne_zero hC hS three_ne_zero
    (by decide : 3 < 1 + 3) (by decide)
  refine ⟨((LinearEquiv.ofBijective _ bijective_groupMap_upperBlock).trans δ).trans
      (LinearEquiv.ofBijective _ b₁),
    (LinearEquiv.ofBijective _ bijective_groupMap_quaternionBlock).trans
      (LinearEquiv.ofBijective _ b₂), fun α => ?_⟩
  obtain ⟨u, hu⟩ := TrivialSpace.exists_eq_three (pull conjFixedMap conjFixedMap_smul 3 α)
  have hv : TrivialSpace.fibre 3 (pull conjFixedMap conjFixedMap_smul 3 α) =
      groupMap (R := ℤ) continuous_snd 3 (groupMap (R := ℤ) continuous_quaternionBlock 3
        (toFibre 3 α)) :=
    (toFibre_pull conjFixedMap conjFixedMap_smul 3 α).trans (groupMap_conjFixedMap _)
  have hu' : u = groupMap (R := ℤ) continuous_fst 1
      (δ (groupMap (R := ℤ) continuous_upperBlock 3 (toFibre 3 α))) := by
    refine eq_groupMap_fst_of_slice hu ((pull_circleSlice α).trans ((hδ 1 _).trans ?_))
    rw [powCoeff_one, one_smul]
    exact congrArg (fun w => tMul rfl (TrivialSpace.oneTensor 1 (δ w)))
      (toFibre_pull upperSphere upperSphere_smul 3 α)
  rw [hv, hu'] at hu
  exact hu

/-- **Exercise VII.14** (Bredon, *Introduction to Compact Transformation Groups*, p. 430): let the
circle `U(1) ⊆ U(3)` act on `SU(3)` by conjugation, and let `α` be a generator of
`Ȟ³_G(SU(3); ℤ) ≅ ℤ`. Then `j^*(α) = 1 ⊗ v + t ⊗ u` with generators `u ∈ Ȟ¹(F; ℤ)` and
`v ∈ Ȟ³(F; ℤ)`, where `F` is the fixed point set `S¹ × S³`. -/
theorem exists_generators_specialUnitary (α : CircleGroup ℤ (specialUnitaryGroup (Fin 3) ℂ) 3)
    (hα : IsGenerator α) :
    ∃ (u : Cech.CohomologyGroup ℤ (Circle × unitary ℍ[ℝ]) 1)
      (v : Cech.CohomologyGroup ℤ (Circle × unitary ℍ[ℝ]) 3), IsGenerator u ∧ IsGenerator v ∧
        pull conjFixedMap conjFixedMap_smul 3 α =
          TrivialSpace.oneTensor 3 v + tMul rfl (TrivialSpace.oneTensor 1 u) := by
  obtain ⟨u, v, h⟩ := exists_equiv_specialUnitary
  have ha := hα.map (toFibre (R := ℤ) (X := specialUnitaryGroup (Fin 3) ℂ) 3).toAddMonoidHom
    bijective_toFibre_specialUnitary.2
  exact ⟨_, _, ha.map u.toLinearMap.toAddMonoidHom u.surjective,
    ha.map v.toLinearMap.toAddMonoidHom v.surjective, h α⟩

end Cohomology

end TopComb.BorelCech
