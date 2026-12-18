module

public import MetricReconstruction.RotationQuotientIntegralStableDuality

import Mathlib.GroupTheory.FiniteAbelian.Duality
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.Category.ModuleCat.ZModCoefficientSequence
import TauCeti.Algebra.Group.TypeTags.Hom
import TauCeti.RingTheory.RootsOfUnity.ZMod

public section

/-! # Exact integral homology in codimension four -/

noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Abelian Metric TauCeti TopComb
  TopComb.Discontinuity

namespace MetricReconstruction

open RegularFrame

/-- The group of homomorphisms to `ZMod m` is noncanonically isomorphic to
a finite abelian group killed by `m`. -/
private def finiteZModDualEquiv (A : Type) [AddCommGroup A] [Finite A]
    (m : ℕ) [NeZero m] (hm : ∀ x : A, m • x = 0) :
    (A →+ ZMod m) ≃+ A := by
  let := hasEnoughRootsOfUnity_multiplicative_zmod_exponent hm
  let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
    (Multiplicative A) (Multiplicative (ZMod m))).some
  let characters : (A →+ ZMod m) ≃+
      Additive (Multiplicative A →* (Multiplicative (ZMod m))ˣ) :=
    { toEquiv := AddMonoidHom.toMultiplicativeUnits
      map_add' := by
        intro f g
        apply MonoidHom.ext
        intro x
        apply Units.ext
        change (↑(AddMonoidHom.toMultiplicativeUnits (f + g) x) : Multiplicative (ZMod m)) =
          ↑(AddMonoidHom.toMultiplicativeUnits f x * AddMonoidHom.toMultiplicativeUnits g x)
        simp only [AddMonoidHom.toMultiplicativeUnits_apply_apply, AddMonoidHom.add_apply,
          ofAdd_add, map_mul] }
  exact characters.trans e.toAdditive

/-- For a finite integral module, the connecting map for reduction modulo
its order identifies the first extension group with its character group. -/
private def finiteIntegralExtEquiv (A : ModuleCat.{0} ℤ) [Finite A] :
    Ext.{0} A (ModuleCat.of ℤ ℤ) 1 ≃+ A := by
  let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  let m := Nat.card A
  let : NeZero m := ⟨Nat.card_pos.ne'⟩
  have hm (x : A) : m • x = 0 := card_nsmul_eq_zero'
  let S := zmodCoefficientSequence.{0} m
  let hS := zmodCoefficientSequence_shortExact.{0} m
  let δ : Ext.{0} A S.X₃ 0 →+ Ext.{0} A S.X₁ 1 := hS.extClass.postcomp A (by decide)
  have hδ : Function.Bijective δ := by
    constructor
    · apply (injective_iff_map_eq_zero δ).mpr
      intro x hx
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ A hS x (by decide : 0 + 1 = 1) hx
      let e₂ : Ext.{0} A S.X₂ 0 ≃+ (A ⟶ S.X₂) := Ext.addEquiv₀
      have hy0 : e₂ y = 0 := by
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun a => ?_
        let f : A ⟶ S.X₂ := e₂ y
        change f.hom a = 0
        have h : m • f.hom a = 0 := by rw [← map_nsmul, hm, map_zero]
        have hdown := congrArg ULift.down h
        change m • (f.hom a).down = 0 at hdown
        apply ULift.down_injective
        exact nsmul_right_injective (NeZero.ne m) (hdown.trans (nsmul_zero _).symm)
      have : y = 0 := e₂.injective (hy0.trans e₂.map_zero.symm)
      rwa [this, Ext.zero_comp, eq_comm] at hy
    · intro x
      have hAnn : (m : ℤ) ∈ Module.annihilator ℤ A :=
        Module.mem_annihilator.mpr fun a => (Nat.cast_smul_eq_nsmul ℤ m a).trans (hm a)
      apply Ext.covariant_sequence_exact₁ A hS x _ (by decide : 0 + 1 = 1)
      change x.comp (Ext.mk₀ ((m : ℤ) • 𝟙 S.X₁)) (add_zero 1) = 0
      exact (Ext.smul_eq_comp_mk₀ x (m : ℤ)).symm.trans
        (Ext.smul_eq_zero_of_mem_annihilator_left hAnn x)
  let eHom : (A ⟶ S.X₃) ≃+ (A →+ ULift.{0} (ZMod m)) :=
    { toFun := fun f => f.hom.toAddMonoidHom
      invFun := fun f => ModuleCat.ofHom
        { toFun := f
          map_add' := f.map_add
          map_smul' := fun r a =>
            (congrArg f (int_smul_eq_zsmul A.isModule r a)).trans
              ((map_zsmul f r a).trans (int_smul_eq_zsmul S.X₃.isModule r (f a)).symm) }
      left_inv := fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
      right_inv := fun _ => AddMonoidHom.ext fun _ => rfl
      map_add' := fun _ _ => rfl }
  let eZ : ModuleCat.of ℤ ℤ ≅ S.X₁ :=
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).symm.toModuleIso
  let eExt := (((linearExtFunctor ℤ (ModuleCat.{0} ℤ) 1).obj (Opposite.op A)).mapIso eZ).toLinearEquiv
  exact eExt.toAddEquiv.trans ((AddEquiv.ofBijective δ hδ).symm.trans
    (Ext.addEquiv₀.trans (eHom.trans
      ((AddEquiv.addMonoidHomCongrRight AddEquiv.ulift).trans
        (finiteZModDualEquiv A m hm)))))

/-- The integral homology four degrees below the top is noncanonically
isomorphic to the torsion subgroup of third integral homology. -/
def rotationQuotientCodimensionFourHomologyEquivThirdTorsion (n : ℕ) (hn : 4 ≤ n) :
    rotationQuotientCodimensionFourHomology n ≃+
      Submodule.torsion ℤ (rotationQuotientThirdHomology n) := by
  let T := ModuleCat.of ℤ (Submodule.torsion ℤ (rotationQuotientThirdHomology n))
  let : Finite T := finite_rotationQuotientThirdHomology_torsion n
  exact (rotationQuotientCodimensionFourHomologyEquivThirdTorsionExt n hn).trans
    (finiteIntegralExtEquiv T)

/-- The codimension-four integral homology of the critical geodesic thickening
is noncanonically isomorphic to the torsion in third homology of the rotation quotient. -/
def criticalGeodesicSphereCodimensionFourHomologyEquivThirdTorsion (n : ℕ) (hn : 4 ≤ n) :
    ((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient n))
        (Real.arccos (-1 / ((n : ℝ) + 1))))))).homology ((n + 1).choose 2 + n - 3) ≃+
      Submodule.torsion ℤ (rotationQuotientThirdHomology n) := by
  let d := (n + 1).choose 2
  let k := d - 5
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  let e := rotationQuotientCodimensionFourHomologyEquivThirdTorsion n hn
  change (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology (d - 4) ≃+
    Submodule.torsion ℤ (rotationQuotientThirdHomology n)) at e
  rw [show d - 4 = k + 1 by omega] at e
  rw [show d + n - 3 = k + (n + 1) + 1 by omega]
  exact (criticalGeodesicSphereHomologySuccIso n k).toLinearEquiv.toAddEquiv.trans e

/-- The codimension-four integral homology of the critical chordal thickening
is noncanonically isomorphic to the torsion in third homology of the rotation quotient. -/
def criticalChordalSphereCodimensionFourHomologyEquivThirdTorsion (n : ℕ) (hn : 4 ≤ n) :
    ((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere n)
        (Real.sqrt (2 + 2 / ((n : ℝ) + 1))))))).homology ((n + 1).choose 2 + n - 3) ≃+
      Submodule.torsion ℤ (rotationQuotientThirdHomology n) := by
  let d := (n + 1).choose 2
  let k := d - 5
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  let e := rotationQuotientCodimensionFourHomologyEquivThirdTorsion n hn
  change (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology (d - 4) ≃+
    Submodule.torsion ℤ (rotationQuotientThirdHomology n)) at e
  rw [show d - 4 = k + 1 by omega] at e
  rw [show d + n - 3 = k + (n + 1) + 1 by omega]
  exact (criticalChordalSphereHomologySuccIso n k).toLinearEquiv.toAddEquiv.trans e

end MetricReconstruction
