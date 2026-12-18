module

public import MetricReconstruction.RotationQuotientCodimensionThreeExponent
public import MetricReconstruction.RotationQuotientThirdTorsion
public import MetricReconstruction.RotationQuotientSpinFinite

import Mathlib.Algebra.Module.PID

@[expose] public section

/-! # Finiteness in codimension three by transfer -/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits TauCeti TopComb TopComb.Discontinuity

namespace MetricReconstruction

open RegularFrame

/-- The integral homology three degrees below the top is finitely generated in
the four- and five-sphere rotation quotients. Its transfer has torsion kernel
and image inside the finitely generated homology of the Spin cover. -/
theorem finite_rotationQuotientCodimensionThreeIntegralHomology
    (n : ℕ) (hn : n = 4 ∨ n = 5) :
    Module.Finite ℤ (rotationQuotientCodimensionThreeHomology n) := by
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let E := TopCat.of (realCliffordSpinGroupZero (n + 1))
  let X := TopCat.of (SimplexRotationQuotient n)
  let G := (SpinSimplexGroup n).op
  let : Finite (SpinSimplexGroup n) := (finite_spinSimplexGroup n).to_subtype
  let : Finite G := Finite.of_equiv _ (SpinSimplexGroup n).equivOp
  let q : E ⟶ X := TopCat.ofHom
    ⟨(QuotientGroup.mk : Rotation n → SimplexRotationQuotient n) ∘ spinProjection n,
      continuous_quotient_mk'.comp (spinProjection n).continuous⟩
  let hq : IsQuotientCoveringMap q G := spinSimplexQuotientCovering n
  have hcard (y : X) : Nat.card (q ⁻¹' {y}) = (n + 2).factorial := by
    obtain ⟨e, rfl⟩ := hq.surjective y
    exact (Nat.card_congr (hq.fiberEquivGroup ⟨e, rfl⟩)).trans (card_binarySimplexGroup n)
  let j := (n + 1).choose 2 - 3
  let R := ModuleCat.of ℤ ℤ
  let A := rotationQuotientCodimensionThreeHomology n
  let B := ((singularChains ℤ).obj E).homology j
  let t : A ⟶ B :=
    HomologicalComplex.homologyMap (hq.isCoveringMap.singularTransfer hq.finite_fiber R) j
  let f : B ⟶ A := SSet.homologyMap (TopCat.toSSet.map q) R j
  have htf : t ≫ f = (n + 2).factorial • 𝟙 _ :=
    hq.isCoveringMap.homologyMap_singularTransfer_comp_homologyMap hq.finite_fiber R hcard j
  let Q := LinearMap.ker ((3 : ℕ) • (LinearMap.id : A →ₗ[ℤ] A))
  have hk : LinearMap.ker t.hom ≤ Q := by
    intro x hx
    change (3 : ℕ) • x = 0
    apply nsmul3_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree n hn
    have ht := ConcreteCategory.congr_hom htf x
    change f.hom (t.hom x) = (n + 2).factorial • x at ht
    rw [LinearMap.mem_ker.mp hx, map_zero] at ht
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, Nat.factorial_pos _, ht.symm⟩
  let eQ := (rotationQuotientCodimensionThreeKerThreeLinearEquiv n hn).symm.toAddEquiv
  let K := LinearMap.ker t.hom
  let : Module ℤ ↥K := K.module
  let : Module ℤ ↥Q := Q.module
  let e : ZMod 3 ≃ₗ[ℤ] Q := eQ.toIntLinearEquiv
  let : Module.Finite ℤ Q := Module.Finite.equiv e
  let inclusion : K →ₗ[ℤ] Q := Submodule.inclusion hk
  let : Module.Finite ℤ K := Module.Finite.of_injective inclusion (Submodule.inclusion_injective hk)
  let : Module.Finite ℤ B := finite_spinIntegralHomology (n + 1) (by omega) j
  let : Module ℤ ↥(LinearMap.range t.hom) := (LinearMap.range t.hom).module
  exact Module.Finite.of_exact (LinearMap.exact_subtype_ker_map t.hom).rangeRestrict
    (LinearMap.surjective_rangeRestrict _)

end MetricReconstruction
