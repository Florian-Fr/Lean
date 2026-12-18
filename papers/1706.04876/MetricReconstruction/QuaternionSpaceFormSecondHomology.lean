module

public import MetricReconstruction.RotationQuotientGroupHomology

import MetricReconstruction.RotationQuotientIntegralCodimensionOne
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
import TauCeti.RepresentationTheory.SU2.BinaryDihedral
import TauCeti.Topology.Algebra.Quaternion.Unitary

public section

/-!
# Second integral homology of quaternion space forms

Right translations of the unit quaternion sphere act trivially on its singular homology.
The covering transfer therefore gives nonzero top integral homology for every quotient by
a finite subgroup. The top local homology and the coefficient sequence then show that
the quotient's second integral homology is torsion-free. It vanishes because transfer to
the sphere kills it.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits Metric Set TauCeti TopComb Topology
open scoped Quaternion

namespace MetricReconstruction

private abbrev QUnit := unitary ℍ[ℝ]
private abbrev E := EuclideanSpace ℝ (Fin 3)

private theorem isTwoConnected_unitQuaternions : TopologicalSpace.IsNConnected 2 QUnit := by
  rw [TopologicalSpace.isNConnected_iff]
  refine ⟨⟨1⟩, fun k hk x => ?_⟩
  let e := Quaternion.unitaryHomeomorphSphere
  have := subsingleton_homotopyGroup_sphere_of_lt (n := 3)
    (show Module.finrank ℝ ℍ[ℝ] = 3 + 1 from Quaternion.finrank_eq_four)
    (N := Fin k) (by simpa using show k < 3 by omega) (e x)
  exact (HomotopyGroup.homeomorphEquiv e x).subsingleton

private def quaternionSphereTopHomologyIso :
    ((singularChains ℤ).obj (TopCat.of QUnit)).homology 3 ≅ ModuleCat.of ℤ ℤ :=
  Quaternion.unitaryHomeomorphSphere.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℤ ℤ) 3 ≪≫
    ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 2).app _).symm ≪≫
    reducedSingularHomologySphereIsoOfFinrankEq (ModuleCat.of ℤ ℤ)
      (F := EuclideanSpace ℝ (Fin 4)) (by simp [Quaternion.finrank_eq_four]) 3 ≪≫
    reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ) (EuclideanSpace.basisFun (Fin 4) ℝ)

private theorem quaternionQuotient_push_transfer (S : Subgroup QUnit) [Finite S]
    (j : ℕ) :
    letI : Finite S.op := Finite.of_equiv _ S.equivOp
    let Z := ModuleCat.of ℤ ℤ
    let p : TopCat.of QUnit ⟶ TopCat.of (QUnit ⧸ S) :=
      TopCat.ofHom ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩
    let c : IsQuotientCoveringMap p S.op :=
      S.isQuotientCoveringMap (Set.toFinite (S : Set QUnit)).isDiscrete
    SSet.homologyMap (TopCat.toSSet.map p) Z j ≫
      HomologicalComplex.homologyMap (c.isCoveringMap.singularTransfer c.finite_fiber Z) j =
        Nat.card S.op • 𝟙 _ := by
  classical
  dsimp only
  let Z := ModuleCat.of ℤ ℤ
  let G := S.op
  let : Finite G := Finite.of_equiv _ S.equivOp
  let : Fintype G := Fintype.ofFinite G
  let p : TopCat.of QUnit ⟶ TopCat.of (QUnit ⧸ S) :=
    TopCat.ofHom ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩
  let c : IsQuotientCoveringMap p G := S.isQuotientCoveringMap (Set.toFinite (S : Set QUnit)).isDiscrete
  let act (g : G) : TopCat.of QUnit ⟶ TopCat.of QUnit :=
    TopCat.ofHom ⟨(g • ·), c.continuous_const_smul g⟩
  have hact (g : G) : SSet.homologyMap (TopCat.toSSet.map (act g)) Z j = 𝟙 _ := by
    let γ : Path (MulOpposite.unop (g : QUnitᵐᵒᵖ)) (1 : QUnit) := PathConnectedSpace.somePath _ _
    let H : TopCat.Homotopy (act g) (𝟙 (TopCat.of QUnit)) :=
      { toFun := fun z => z.2 * γ z.1
        continuous_toFun := continuous_snd.mul (γ.continuous.comp continuous_fst)
        map_zero_left := fun x => by
          change x * γ 0 = x * MulOpposite.unop (g : QUnitᵐᵒᵖ)
          rw [γ.source]
        map_one_left := fun x => by
          change x * γ 1 = x
          rw [γ.target, mul_one] }
    have h := H.congr_homologyMap_singularChainComplexFunctor Z j
    rw [singularChainComplexFunctor_obj_map, singularChainComplexFunctor_obj_map] at h
    change SSet.homologyMap (TopCat.toSSet.map (act g)) Z j =
      SSet.homologyMap (TopCat.toSSet.map (𝟙 (TopCat.of QUnit))) Z j at h
    rwa [TopCat.toSSet.map_id, SSet.homologyMap_id] at h
  change HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map p) Z) j ≫
    HomologicalComplex.homologyMap (c.isCoveringMap.singularTransfer c.finite_fiber Z) j = _
  rw [← HomologicalComplex.homologyMap_comp, c.chainComplexMap_comp_singularTransfer Z]
  change (HomologicalComplex.homologyFunctor _ _ j).map (∑ g : G,
    SSet.chainComplexMap (TopCat.toSSet.map (act g)) Z) = _
  rw [Functor.map_sum]
  change (∑ g : G, SSet.homologyMap (TopCat.toSSet.map (act g)) Z j) = _
  simp only [hact, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rfl

/-- Every finite quotient of the unit quaternion sphere has vanishing second integral homology. -/
theorem isZero_quaternionSpaceFormSecondHomology (S : Subgroup (unitary ℍ[ℝ])) [Finite S] :
    IsZero (((singularChains ℤ).obj (TopCat.of ((unitary ℍ[ℝ]) ⧸ S))).homology 2) := by
  let X := QUnit ⧸ S
  let G := S.op
  let : Finite G := Finite.of_equiv _ S.equivOp
  let : CompactSpace QUnit := Quaternion.unitaryHomeomorphSphere.symm.compactSpace
  let : CompactSpace X := inferInstanceAs (CompactSpace (QUnit ⧸ S))
  let : IsClosed (S : Set QUnit) := (Set.toFinite (S : Set QUnit)).isClosed
  let : T2Space X := inferInstanceAs (T2Space (QUnit ⧸ S))
  let c := S.isQuotientCoveringMap (Set.toFinite (S : Set QUnit)).isDiscrete
  let : PathConnectedSpace X := c.surjective.pathConnectedSpace c.continuous
  let : Fact (Module.finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩
  let : ChartedSpace E QUnit := Quaternion.unitaryHomeomorphSphere.symm.chartedSpace
  let : ChartedSpace E X := c.isLocalHomeomorph.chartedSpace c.surjective
  let Z := ModuleCat.of ℤ ℤ
  let p : TopCat.of QUnit ⟶ TopCat.of X := TopCat.ofHom ⟨QuotientGroup.mk, c.continuous⟩
  let H (Y : TopCat.{0}) (j : ℕ) := (TopCat.toSSet.obj Y).homology Z j
  let f (j : ℕ) := SSet.homologyMap (TopCat.toSSet.map p) Z j
  let t (j : ℕ) := HomologicalComplex.homologyMap (c.isCoveringMap.singularTransfer
    (p := p) c.finite_fiber Z) j
  let d := Nat.card G
  have hd : d ≠ 0 := Nat.card_pos.ne'
  let eTop : H (TopCat.of QUnit) 3 ≃ₗ[ℤ] ℤ := quaternionSphereTopHomologyIso.toLinearEquiv
  let γ := eTop.symm 1
  have hft : f 3 ≫ t 3 = d • 𝟙 (H (TopCat.of QUnit) 3) := quaternionQuotient_push_transfer S 3
  have hμ : f 3 γ ≠ 0 := by
    intro h
    have he := congrArg (fun u : H (TopCat.of QUnit) 3 ⟶ H (TopCat.of QUnit) 3 =>
      eTop (u γ)) hft
    change eTop (t 3 (f 3 γ)) = eTop (d • eTop.symm 1) at he
    rw [h, map_zero, map_zero, map_nsmul, LinearEquiv.apply_symm_apply,
      nsmul_eq_mul, mul_one] at he
    exact hd (Int.natCast_eq_zero.mp he.symm)
  let x : X := QuotientGroup.mk (1 : QUnit)
  have hx (b : X) : Nat.card (p ⁻¹' {b}) = d := by
    obtain ⟨a, ha⟩ := c.surjective b
    exact Nat.card_congr (c.fiberEquivGroup ⟨a, ha⟩)
  have htf : t 2 ≫ f 2 = d • 𝟙 (H (TopCat.of X) 2) :=
    c.isCoveringMap.homologyMap_singularTransfer_comp_homologyMap c.finite_fiber Z hx 2
  have hz : IsZero (H (TopCat.of QUnit) 2) :=
    isTwoConnected_unitQuaternions.isZero_singularHomology ℤ (by decide) le_rfl
  rw [hz.eq_of_tgt (t 2) 0, zero_comp] at htf
  let e := (LinearEquiv.ofBijective (singularHomologyToLocalHomology Z x 3)
    (singularHomologyToLocalHomology_bijective_of_ne_zero Z (LinearEquiv.refl ℤ ℤ)
      (by simp [E] : Module.finrank ℝ E = 3) x hμ)).trans
    (localHomologySingletonLinearEquiv Z (by simp [E] : Module.finrank ℝ E = 3)
      (LinearEquiv.refl ℤ ℤ) x)
  change IsZero (H (TopCat.of X) 2)
  have hinj (m : ℕ) (hm : m ≠ 0) : Function.Injective fun u : H (TopCat.of X) 2 => m • u := by
    induction m using Nat.recOnMul with
    | zero => exact (hm rfl).elim
    | one =>
      intro u v h
      simpa only [one_nsmul] using h
    | prime q hq =>
      let : Fact q.Prime := ⟨hq⟩
      exact codimensionOne_mul_prime_injective x e q
    | mul a b ha hb =>
      intro u v huv
      exact ha (mul_ne_zero_iff.mp hm).1 (hb (mul_ne_zero_iff.mp hm).2
        (by simpa only [mul_nsmul] using huv))
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine (subsingleton_iff_forall_eq 0).mpr fun u => hinj d hd ?_
  let K := H (TopCat.of X) 2
  have hu := congrArg (fun f : K ⟶ K => f.hom u) htf.symm
  have hz' : (0 : K →ₗ[ℤ] K) u = 0 := rfl
  rw [ModuleCat.hom_nsmul, ModuleCat.hom_id, ModuleCat.hom_zero, hz',
    ← Nat.cast_smul_eq_nsmul ℤ] at hu
  change (d : ℤ) • u = 0 at hu
  change d • u = d • (0 : K)
  rw [nsmul_zero]
  exact (natCast_zsmul u d).symm.trans hu

/-- Every finite dicyclic group has vanishing second integral homology, via its free
action by translations on the unit quaternion sphere. -/
theorem subsingleton_quaternionGroup_groupHomology_two (m : ℕ) [NeZero m] :
    Subsingleton (groupHomology (Rep.trivial ℤ (QuaternionGroup m) ℤ) 2) := by
  let f := Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm.toMonoidHom.comp
    (SU2.binaryDihedralHom m)
  have hf : Function.Injective f :=
    Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm.injective.comp
      (SU2.binaryDihedralHom_injective m)
  let S := f.range
  let e₁ : QuaternionGroup m ≃* S := MonoidHom.ofInjective hf
  let : Finite S := Finite.of_equiv _ e₁.toEquiv
  let c := S.isQuotientCoveringMap (Set.toFinite (S : Set QUnit)).isDiscrete
  let e₂ : S ≃* S.op := (MulEquiv.inv' S).trans S.mopMulEquivOp
  let e₃ := quotientHomologyIsoGroupHomology c ℤ isTwoConnected_unitQuaternions (le_rfl (a := 2))
  let : Subsingleton (((singularChains ℤ).obj (TopCat.of (QUnit ⧸ S))).homology 2) :=
    ModuleCat.subsingleton_of_isZero (isZero_quaternionSpaceFormSecondHomology S)
  let : Subsingleton (groupHomology (Rep.trivial ℤ S.op ℤ) 2) :=
    e₃.toLinearEquiv.symm.injective.subsingleton
  exact (e₁.trans e₂).subsingleton_groupHomology


/-- The dicyclic group of order sixteen has vanishing second integral group homology. -/
theorem subsingleton_quaternionGroupFour_groupHomology_two :
    Subsingleton (groupHomology (Rep.trivial ℤ (QuaternionGroup 4) ℤ) 2) :=
  subsingleton_quaternionGroup_groupHomology_two 4

end MetricReconstruction
