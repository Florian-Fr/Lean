module

public import MetricReconstruction.RotationQuotientCodimensionThreeCyclic
public import MetricReconstruction.RotationQuotientIntegralRank
public import MetricReconstruction.RotationQuotientThirdTorsion

import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

@[expose] public section

/-!
# The free and torsion summands in codimension three

The coefficient sequence identifies the three-torsion subgroup from the exact
second integral homology. Finite generation and the rank calculation split
off a copy of the integers.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits TauCeti TopComb

namespace MetricReconstruction

open RegularFrame

/-- For the four- through seven-sphere quotients, the free summand in codimension three
is a copy of the integers. -/
theorem rotationQuotientCodimensionThreeHomology_prod_torsion (n : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 7)
    [Module.Finite ℤ (rotationQuotientCodimensionThreeHomology n)] :
    Nonempty (rotationQuotientCodimensionThreeHomology n ≃ₗ[ℤ]
      ℤ × Submodule.torsion ℤ (rotationQuotientCodimensionThreeHomology n)) := by
  let A := rotationQuotientCodimensionThreeHomology n
  let T := Submodule.torsion ℤ A
  let : Module ℤ (A ⧸ T) := Submodule.Quotient.module T
  let : Module.Finite ℤ A := inferInstanceAs (Module.Finite ℤ (rotationQuotientCodimensionThreeHomology n))
  let : Module.Free ℤ (A ⧸ T) := inferInstanceAs (Module.Free ℤ (A ⧸ Submodule.torsion ℤ A))
  have hq : Module.finrank ℤ (A ⧸ T) = 1 :=
    (finrank_quotient_eq_of_le_torsion le_rfl).trans
      (finrank_rotationQuotientCodimensionThreeIntegralHomology n hn hn')
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hq
  obtain ⟨s, hs⟩ := Module.projective_lifting_property T.mkQ LinearMap.id T.mkQ_surjective
  let : Module ℤ ↥T := T.module
  let : Module ℤ (↥T × (A ⧸ T)) := Prod.instModule
  let split := lequivProdOfRightSplitExact T.injective_subtype
    (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) hs
  let swap : (↥T × (A ⧸ T)) ≃+ ((A ⧸ T) × ↥T) := AddEquiv.prodComm
  let reorder := swap.trans (e.symm.toAddEquiv.prodCongr (AddEquiv.refl T))
  exact ⟨(split.toAddEquiv.symm.trans reorder).toIntLinearEquiv⟩

/-- In dimensions four and five, a torsion exponent of three identifies the
entire codimension-three homology as the integers with one cyclic summand of
order three. -/
theorem rotationQuotientCodimensionThreeHomology_equiv_int_prod_zmodThree_of_exponent
    (n : ℕ) (hn : n = 4 ∨ n = 5)
    [Module.Finite ℤ (rotationQuotientCodimensionThreeHomology n)]
    (h : ∀ x : rotationQuotientCodimensionThreeHomology n, IsOfFinAddOrder x → (3 : ℕ) • x = 0) :
    Nonempty (rotationQuotientCodimensionThreeHomology n ≃ₗ[ℤ] ℤ × ZMod 3) := by
  obtain ⟨e⟩ := rotationQuotientCodimensionThreeHomology_prod_torsion n (by omega) (by omega)
  let A := rotationQuotientCodimensionThreeHomology n
  let T := Submodule.torsion ℤ A
  let K := LinearMap.ker ((3 : ℕ) • (LinearMap.id : A →ₗ[ℤ] A))
  have hT : T = K := by
    ext x
    change x ∈ Submodule.torsion ℤ A ↔ (3 : ℕ) • x = 0
    have ht : x ∈ Submodule.torsion ℤ A ↔ IsOfFinAddOrder x := by
      rw [Submodule.mem_torsion_iff, isOfFinAddOrder_iff_zsmul_eq_zero]
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨a, mem_nonZeroDivisors_iff_ne_zero.mp a.property,
          (int_smul_eq_zsmul A.isModule a x).symm.trans ha⟩
      · rintro ⟨a, ha, hx⟩
        exact ⟨⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩,
          (int_smul_eq_zsmul A.isModule a x).trans hx⟩
    exact ht.trans ⟨h x, fun hx => isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3, by decide, hx⟩⟩
  let eK := (rotationQuotientCodimensionThreeKerThreeLinearEquiv n hn).toAddEquiv
  let : Module ℤ ↥T := T.module
  let : Module ℤ ↥K := K.module
  let eT := (LinearEquiv.ofEq T K hT).toAddEquiv.trans eK
  exact ⟨(e.toAddEquiv.trans ((AddEquiv.refl ℤ).prodCongr eT)).toIntLinearEquiv⟩

end MetricReconstruction
