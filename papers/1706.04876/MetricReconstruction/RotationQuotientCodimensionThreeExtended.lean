module

public import MetricReconstruction.RotationQuotientCodimensionThreeRank
public import MetricReconstruction.RotationQuotientCodimensionThreeUniversalCoefficient
public import MetricReconstruction.RotationQuotientFiniteCW
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

public section

/-! # Integral codimension-three decomposition of rotation quotients -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian Limits TauCeti

namespace MetricReconstruction

open RegularFrame

/-- From sphere dimension four on, codimension-three integral homology is the product
of one copy of the integers and the first extension group of second homology. -/
theorem rotationQuotientCodimensionThreeHomology_equiv_int_prod_ext (n : ℕ) (hn : 4 ≤ n) :
    Nonempty (rotationQuotientCodimensionThreeHomology n ≃+
      ℤ × Ext (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2)
        (ModuleCat.of ℤ ℤ) 1) := by
  let A := rotationQuotientCodimensionThreeHomology n
  let T := Submodule.torsion ℤ A
  let : Module ℤ (A ⧸ T) := Submodule.Quotient.module T
  let : Module.Finite ℤ A := finite_rotationQuotientIntegralHomology n ((n + 1).choose 2 - 3)
  let : Module.Free ℤ (A ⧸ T) := inferInstanceAs (Module.Free ℤ (A ⧸ Submodule.torsion ℤ A))
  have hq : Module.finrank ℤ (A ⧸ T) = 1 := (finrank_quotient_eq_of_le_torsion le_rfl).trans
    (finrank_rotationQuotientCodimensionThreeIntegralHomology_of_ge_four n hn)
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hq
  obtain ⟨s, hs⟩ := Module.projective_lifting_property T.mkQ LinearMap.id T.mkQ_surjective
  let : Module ℤ ↥T := T.module
  let : Module ℤ (↥T × (A ⧸ T)) := Prod.instModule
  let split := lequivProdOfRightSplitExact T.injective_subtype
    (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) hs
  let eSub : T ≃+ T.toAddSubgroup :=
    { toFun := fun x => ⟨x.val, x.property⟩
      invFun := fun x => ⟨x.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have hT : T.toAddSubgroup = AddCommGroup.torsion A := by
    let F (I : Module ℤ A) : AddSubgroup A :=
      @Submodule.toAddSubgroup ℤ A _ _ I (@Submodule.torsion ℤ A _ _ I)
    exact (congrArg F (Subsingleton.elim A.isModule (AddCommGroup.toIntModule A))).trans
      (Submodule.torsion_int (G := A))
  let eT := eSub.trans ((AddEquiv.addSubgroupCongr hT).trans
    (rotationQuotientCodimensionThreeTorsionEquivExt n (by omega)))
  let swap : (↥T × (A ⧸ T)) ≃+ ((A ⧸ T) × ↥T) := AddEquiv.prodComm
  exact ⟨split.toAddEquiv.symm.trans (swap.trans (e.symm.toAddEquiv.prodCongr eT))⟩

/-- Vanishing of second integral homology makes codimension-three integral homology
infinite cyclic, in sphere dimensions at least four. -/
theorem rotationQuotientCodimensionThreeHomology_equiv_int_of_isZero_secondHomology
    (n : ℕ) (hn : 4 ≤ n)
    (h₂ : IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2)) :
    Nonempty (rotationQuotientCodimensionThreeHomology n ≃+ ℤ) := by
  let A := rotationQuotientCodimensionThreeHomology n
  let T := AddCommGroup.torsion A
  let B := Ext (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2)
    (ModuleCat.of ℤ ℤ) 1
  let : Subsingleton T := (subsingleton_iff_forall_eq 0).mpr fun x => by
    apply Subtype.ext
    have h := nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree_of_secondHomology
      n (by omega) 1 (by rw [one_nsmul]; exact h₂.eq_of_src _ _) x.val x.property
    change x.val = (0 : A)
    exact (one_nsmul x.val).symm.trans h
  let : Subsingleton B :=
    (rotationQuotientCodimensionThreeTorsionEquivExt n (by omega)).symm.injective.subsingleton
  let : Unique B := uniqueOfSubsingleton 0
  obtain ⟨e⟩ := rotationQuotientCodimensionThreeHomology_equiv_int_prod_ext n hn
  exact ⟨e.trans AddEquiv.prodUnique⟩

end MetricReconstruction
