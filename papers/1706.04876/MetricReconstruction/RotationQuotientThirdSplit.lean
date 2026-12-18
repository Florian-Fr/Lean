module

public import MetricReconstruction.RotationQuotientFiniteCW
public import MetricReconstruction.RotationQuotientThirdCore

import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import TauCeti.LinearAlgebra.Exact

@[expose] public section

/-!
# The free and torsion parts of third integral homology

Finite CW type and the rational Betti number give the splitting in degree three.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Module TauCeti

namespace MetricReconstruction

/-- The third integral homology of the rotation quotient splits into the integers
and its torsion subgroup in sphere dimensions at least four. -/
theorem rotationQuotientThirdHomology_prod_torsion (n : ℕ) (hn : 4 ≤ n) :
    Nonempty (rotationQuotientThirdHomology n ≃ₗ[ℤ]
      ℤ × Submodule.torsion ℤ (rotationQuotientThirdHomology n)) := by
  let A := rotationQuotientThirdHomology n
  let T := Submodule.torsion ℤ A
  let : Module ℤ (A ⧸ T) := Submodule.Quotient.module T
  let : Module.Finite ℤ A := finite_rotationQuotientIntegralHomology n 3
  let : Module.Free ℤ (A ⧸ T) := inferInstanceAs (Module.Free ℤ (A ⧸ Submodule.torsion ℤ A))
  have hq : finrank ℤ (A ⧸ T) = 1 :=
    (finrank_quotient_eq_of_le_torsion le_rfl).trans
      (finrank_rotationQuotientThirdIntegralHomology n hn)
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hq
  obtain ⟨s, hs⟩ := Module.projective_lifting_property T.mkQ LinearMap.id T.mkQ_surjective
  let : Module ℤ ↥T := T.module
  let : Module ℤ (↥T × (A ⧸ T)) := Prod.instModule
  let split := lequivProdOfRightSplitExact T.injective_subtype
    (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) hs
  let swap : (↥T × (A ⧸ T)) ≃+ ((A ⧸ T) × ↥T) := AddEquiv.prodComm
  let reorder := swap.trans (e.symm.toAddEquiv.prodCongr (AddEquiv.refl T))
  exact ⟨(split.toAddEquiv.symm.trans reorder).toIntLinearEquiv⟩

/-- The torsion subgroup of third integral homology is finite. -/
theorem finite_rotationQuotientThirdHomology_torsion (n : ℕ) :
    Finite (Submodule.torsion ℤ (rotationQuotientThirdHomology n)) := by
  let A := rotationQuotientThirdHomology n
  let T := Submodule.torsion ℤ A
  let : Module.Finite ℤ A := finite_rotationQuotientIntegralHomology n 3
  have hM : T.module = AddCommGroup.toIntModule T := Subsingleton.elim _ _
  have hF : @Module.Finite ℤ T _ _ (AddCommGroup.toIntModule T) :=
    hM ▸ (inferInstance : @Module.Finite ℤ T _ _ T.module)
  let : AddGroup.FG T := Module.Finite.iff_addGroup_fg.mp hF
  refine AddCommGroup.finite_of_fg_isAddTorsion T fun x => ?_
  have hx := x.property
  rw [Submodule.mem_torsion_iff] at hx
  obtain ⟨r, hz⟩ := hx
  apply isOfFinAddOrder_iff_zsmul_eq_zero.mpr
  refine ⟨(r : ℤ), mem_nonZeroDivisors_iff_ne_zero.mp r.property, Subtype.ext ?_⟩
  exact (int_smul_eq_zsmul A.isModule r x.val).symm.trans hz

end MetricReconstruction
