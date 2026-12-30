module

public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SimplyConnected
public import TauCeti.Topology.Algebra.Quaternion.Symplectic.SimplyConnected

import TauCeti.AlgebraicTopology.Singular.Fibration.FiberInclusion
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.LinearAlgebra.CliffordAlgebra.CentralSimple.Even
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.LowRank.Five
import TauCeti.LinearAlgebra.Matrix.TensorProduct

@[expose] public section

/-!
# The compact spin group in dimension five

The positive five-dimensional Clifford generators act by self-adjoint quaternionic
matrices. The representation identifies the even Clifford algebra with the two by
two matrices and identifies Clifford reversal with conjugate transpose.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Matrix Module TauCeti
open scoped Quaternion

namespace TopComb.CriticalSphere

private abbrev SpinFiveForm := realCliffordForm 5 0
private abbrev QuaternionMatrix := Matrix (Fin 2) (Fin 2) ℍ[ℝ]

private def spinFiveVectorQuaternion (v : Fin 5 → ℝ) : ℍ[ℝ] :=
  ⟨v 0, v 1, v 2, v 3⟩

private def spinFiveVectorMatrix : (Fin 5 → ℝ) →ₗ[ℝ] QuaternionMatrix where
  toFun v :=
    !![(v 4 : ℍ[ℝ]), spinFiveVectorQuaternion v;
       star (spinFiveVectorQuaternion v), -(v 4 : ℍ[ℝ])]
  map_add' v w := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [spinFiveVectorQuaternion] <;> ring
  map_smul' r v := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [spinFiveVectorQuaternion]

private theorem spinFiveVectorMatrix_sq (v : Fin 5 → ℝ) :
    spinFiveVectorMatrix v * spinFiveVectorMatrix v =
      algebraMap ℝ QuaternionMatrix (SpinFiveForm v) := by
  have hv : SpinFiveForm v = ∑ i, v i ^ 2 := by
    simp [SpinFiveForm, realCliffordForm_zero_eq_weightedSumSquares_one,
      QuadraticMap.weightedSumSquares_apply, pow_two]
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [spinFiveVectorMatrix, spinFiveVectorQuaternion, hv, Fin.sum_univ_succ,
      Matrix.mul_apply, Algebra.algebraMap_eq_smul_one, pow_two] <;> ring

private theorem spinFiveVectorMatrix_star (v : Fin 5 → ℝ) :
    star (spinFiveVectorMatrix v) = spinFiveVectorMatrix v := by
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [spinFiveVectorMatrix]

private def spinFiveAlgebraMap : CliffordAlgebra SpinFiveForm →ₐ[ℝ] QuaternionMatrix :=
  CliffordAlgebra.lift SpinFiveForm ⟨spinFiveVectorMatrix, spinFiveVectorMatrix_sq⟩

private theorem spinFiveAlgebraMap_reverse (x : CliffordAlgebra SpinFiveForm) :
    spinFiveAlgebraMap (reverse x) = star (spinFiveAlgebraMap x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp
  | ι v => simp [spinFiveAlgebraMap, spinFiveVectorMatrix_star]
  | mul x y hx hy => simp [reverse.map_mul, hx, hy]
  | add x y hx hy => simp [map_add, hx, hy]

private def spinFiveEvenAlgebraMap : even SpinFiveForm →ₐ[ℝ] QuaternionMatrix :=
  spinFiveAlgebraMap.comp (even SpinFiveForm).val

private theorem spinFiveForm_nondegenerate : SpinFiveForm.Nondegenerate := by
  exact nondegenerate_realCliffordForm 5 0

private theorem spinFiveEvenAlgebraMap_bijective : Function.Bijective spinFiveEvenAlgebraMap := by
  have hdim : finrank ℝ (Fin 5 → ℝ) = 5 := by simp
  let : IsSimpleRing (even SpinFiveForm) :=
    TauCeti.CliffordAlgebra.isSimpleRing_even_of_odd_finrank
      spinFiveForm_nondegenerate (by rw [hdim]; decide)
  have hinj : Function.Injective spinFiveEvenAlgebraMap := spinFiveEvenAlgebraMap.toRingHom.injective
  have hEq : finrank ℝ (even SpinFiveForm) = finrank ℝ QuaternionMatrix := by
    rw [CliffordAlgebra.finrank_even, hdim, Module.finrank_matrix, Quaternion.finrank_eq_four]
    decide
  refine ⟨hinj, ?_⟩
  change Function.Surjective spinFiveEvenAlgebraMap.toLinearMap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEq).mp hinj

/-- The even Clifford algebra of the positive five-dimensional real form is the
quaternion matrix algebra, with reversal carried to conjugate transpose. -/
@[no_expose] def spinFiveEvenQuaternionMatrixEquiv :
    even (realCliffordForm 5 0) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  AlgEquiv.ofBijective spinFiveEvenAlgebraMap spinFiveEvenAlgebraMap_bijective

/-- Clifford reversal acts by conjugate transpose in the quaternion matrix model. -/
theorem spinFiveEvenQuaternionMatrixEquiv_reverse (x : even (realCliffordForm 5 0)) :
    spinFiveEvenQuaternionMatrixEquiv (reverseEven (realCliffordForm 5 0) x) =
      star (spinFiveEvenQuaternionMatrixEquiv x) := by
  unfold spinFiveEvenQuaternionMatrixEquiv
  change spinFiveAlgebraMap (reverseEven SpinFiveForm x).val = star (spinFiveAlgebraMap x.val)
  rw [coe_reverseEven_apply, spinFiveAlgebraMap_reverse]

private def spinFiveEquivEvenUnitary : spinGroup SpinFiveForm ≃* evenUnitaryGroup SpinFiveForm :=
  MulEquiv.ofBijective (spinGroupToEvenUnitary SpinFiveForm)
    ⟨spinGroupToEvenUnitary_injective SpinFiveForm, fun x => by
      have hx : (x : (CliffordAlgebra SpinFiveForm)ˣ) ∈
          (spinGroup.toUnits : spinGroup SpinFiveForm →* (CliffordAlgebra SpinFiveForm)ˣ).range := by
        rw [range_spinGroup_toUnits_eq_evenUnitaryGroup _ spinFiveForm_nondegenerate (by simp)
          (by simp)]
        exact x.property
      obtain ⟨s, hs⟩ := hx
      exact ⟨s, Subtype.ext (by simpa only [coe_spinGroupToEvenUnitary_apply] using hs)⟩⟩

private def spinFiveQuaternionUnitaryEquiv :
    spinGroup SpinFiveForm ≃* unitary QuaternionMatrix :=
  spinFiveEquivEvenUnitary.trans (evenUnitaryGroupEquivUnitaryOfAlgEquiv SpinFiveForm
    spinFiveEvenQuaternionMatrixEquiv spinFiveEvenQuaternionMatrixEquiv_reverse)

private theorem continuous_spinFiveQuaternionUnitaryEquiv :
    Continuous spinFiveQuaternionUnitaryEquiv := by
  apply continuous_induced_rng.mpr
  have hfun : Subtype.val ∘ spinFiveQuaternionUnitaryEquiv =
      fun s : spinGroup SpinFiveForm => spinFiveAlgebraMap (s : CliffordAlgebra SpinFiveForm) := by
    funext s
    change Subtype.val
      (evenUnitaryGroupEquivUnitaryOfAlgEquiv SpinFiveForm spinFiveEvenQuaternionMatrixEquiv
        spinFiveEvenQuaternionMatrixEquiv_reverse (spinGroupToEvenUnitary SpinFiveForm s)) = _
    rw [coe_evenUnitaryGroupEquivUnitaryOfAlgEquiv_apply]
    unfold spinFiveEvenQuaternionMatrixEquiv
    rw [AlgEquiv.ofBijective_apply]
    change spinFiveAlgebraMap
      (evenUnitaryGroupEvenPart SpinFiveForm (spinGroupToEvenUnitary SpinFiveForm s)).val = _
    simp only [coe_evenUnitaryGroupEvenPart, coe_spinGroupToEvenUnitary_apply]
    rfl
  rw [hfun]
  exact spinFiveAlgebraMap.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val

/-- Compact `Spin(5)` and the group of two by two quaternionic unitary matrices
are continuously multiplicatively equivalent. -/
@[no_expose] def spinFiveContinuousMulEquivQuaternionUnitary :
    realCliffordSpinGroupZero 5 ≃ₜ* unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :=
  ContinuousMulEquiv.mk spinFiveQuaternionUnitaryEquiv continuous_spinFiveQuaternionUnitaryEquiv
    (continuous_spinFiveQuaternionUnitaryEquiv.continuous_symm_of_equiv_compact_to_t2
      (f := spinFiveQuaternionUnitaryEquiv.toEquiv))

private def unitaryQuaternionMatrixOneHomeomorph :
    unitary (Matrix (Fin 1) (Fin 1) ℍ[ℝ]) ≃ₜ unitary ℍ[ℝ] := by
  let e : Matrix (Fin 1) (Fin 1) ℍ[ℝ] ≃⋆* ℍ[ℝ] :=
    { (Matrix.finOneAlgEquiv ℝ ℍ[ℝ]).symm.toMulEquiv with
      map_star' := fun M => by
        change (Matrix.finOneAlgEquiv ℝ ℍ[ℝ]).symm (star M) =
          star ((Matrix.finOneAlgEquiv ℝ ℍ[ℝ]).symm M)
        simp }
  let f := Unitary.mapEquiv e
  refine ⟨f.toEquiv, continuous_induced_rng.mpr ?_, continuous_induced_rng.mpr ?_⟩
  · exact (Matrix.finOneAlgEquiv ℝ ℍ[ℝ]).symm.toLinearMap.continuous_of_finiteDimensional.comp
      continuous_subtype_val
  · exact (Matrix.finOneAlgEquiv ℝ ℍ[ℝ]).toLinearMap.continuous_of_finiteDimensional.comp
      continuous_subtype_val

/-- Below degree six, the integral homology of compact `Spin(5)` agrees with that
of the unit quaternions. -/
@[no_expose] def spinFiveIntegralHomologyIsoQuaternionSphere (j : ℕ) (hj : j < 6) :
    ((singularChains ℤ).obj (TopCat.of (realCliffordSpinGroupZero 5))).homology j ≅
      ((singularChains ℤ).obj (TopCat.of (Metric.sphere (0 : ℍ[ℝ]) 1))).homology j := by
  let R := ModuleCat.of ℤ ℤ
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj R
  let f := TopCat.ofHom ⟨Matrix.unitaryOneBlockSucc ℍ[ℝ] 1,
    Matrix.continuous_unitaryOneBlockSucc⟩
  let : IsIso (H.map f) :=
    (isNConnected_unitaryOneBlockSucc_quaternion 1).isIso_singularHomologyMap ℤ hj
  let e := spinFiveContinuousMulEquivQuaternionUnitary.toHomeomorph.toHomotopyEquiv
  let e' := unitaryQuaternionMatrixOneHomeomorph.trans Quaternion.unitaryHomeomorphSphere
  exact e.singularHomologyIso R j ≪≫ (asIso (H.map f)).symm ≪≫
    e'.toHomotopyEquiv.singularHomologyIso R j

/-- The third integral homology of compact `Spin(5)` is a copy of the integers. -/
@[no_expose] def spinFiveThirdIntegralHomologyIso :
    ((singularChains ℤ).obj (TopCat.of (realCliffordSpinGroupZero 5))).homology 3 ≅
      ModuleCat.of ℤ ℤ := by
  let R := ModuleCat.of ℤ ℤ
  let S := TopCat.of (Metric.sphere (0 : ℍ[ℝ]) 1)
  let b : OrthonormalBasis (Fin (3 + 1)) ℝ ℍ[ℝ] :=
    (stdOrthonormalBasis ℝ ℍ[ℝ]).reindex (finCongr Quaternion.finrank_eq_four)
  exact spinFiveIntegralHomologyIsoQuaternionSphere 3 (by decide) ≪≫
    ((reducedSingularHomologySuccIso R 2).app S).symm ≪≫ reducedSingularHomologySphereIso R b

/-- Compact `Spin(5)` has zero fourth integral homology. -/
theorem isZero_spinFiveFourthIntegralHomology :
    Limits.IsZero (((singularChains ℤ).obj (TopCat.of (realCliffordSpinGroupZero 5))).homology 4) := by
  let R := ModuleCat.of ℤ ℤ
  let S := TopCat.of (Metric.sphere (0 : ℍ[ℝ]) 1)
  exact (isZero_reducedSingularHomologyFunctor_sphere_of_ne R
    (show finrank ℝ ℍ[ℝ] = 3 + 1 from Quaternion.finrank_eq_four) (by decide)).of_iso
      (spinFiveIntegralHomologyIsoQuaternionSphere 4 (by decide) ≪≫
        ((reducedSingularHomologySuccIso R 3).app S).symm)

end TopComb.CriticalSphere
