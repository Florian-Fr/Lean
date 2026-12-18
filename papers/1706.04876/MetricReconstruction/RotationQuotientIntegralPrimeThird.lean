module

public import MetricReconstruction.RotationQuotientIntegralStable
public import MetricReconstruction.RotationQuotientIntegralPrimeChains

import TauCeti.AlgebraicTopology.Singular.ModuleChains.Resolution

import TauCeti.RepresentationTheory.Homological.TateCohomology.HomologySequence
import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree

import TauCeti.AlgebraicTopology.Singular.Reduced

public section

/-!
# Integral torsion in degree three and deck-group homology
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits TauCeti TopComb TopComb.Discontinuity

namespace MetricReconstruction

variable {G : Type} [Group G] [Fintype G]

/-- The Tate group controlling torsion in degree-three coinvariant homology embeds
in third group homology if the cover's homology in degrees zero and three is the
trivial integral representation. -/
theorem exists_tateNegOneOpcyclesThree_embedding_groupHomology
    (C : ChainComplex (Rep.{0} ℤ G) ℕ)
    (hproj : ∀ i, Module.Projective (MonoidAlgebra ℤ G) (C.X i).ρ.asModule)
    (h₁ : C.ExactAt 1) (h₂ : C.ExactAt 2) (h₄ : C.ExactAt 4)
    (e₀ : C.homology 0 ≅ Rep.trivial ℤ G ℤ) (e₃ : C.homology 3 ≅ Rep.trivial ℤ G ℤ) :
    ∃ f : tateCohomology (C.opcycles 3) (-1) ⟶ groupHomology (Rep.trivial ℤ G ℤ) 3,
      Function.Injective f := by
  let z := (shortExact_fromOpcycles_pOpcycles C 3 h₄).choose
  have hOp := (shortExact_fromOpcycles_pOpcycles C 3 h₄).choose_spec
  let eOp := @tateShiftIso ℤ G _ _ _ (ShortComplex.mk _ _ z) hOp (-1) (hproj 3)
  let f := (shortExact_topCycles C 3 h₄).choose
  let hf := (shortExact_topCycles C 3 h₄).choose_spec.choose
  have hS := (shortExact_topCycles C 3 h₄).choose_spec.choose_spec
  have hz : IsZero (tateCohomology (C.homology 3) (-1)) :=
    (ModuleCat.isZero_iff_subsingleton.mpr inferInstance :
      IsZero (tateCohomology (Rep.trivial ℤ G ℤ) (-1))).of_iso
        ((tateCohomologyFunctor (-1)).mapIso e₃)
  let u := (tateCohomologyFunctor 0).map f
  have hm : Mono u := (_root_.TateCohomology.exact₁ hS (-1)).mono_g (hz.eq_of_src _ _)
  let eCycles := tateOpcyclesZeroIsoTateCyclesThree C hproj h₁ h₂ (-4)
  have hr : (-4 : ℤ) + 1 + 1 + 1 + 1 = 0 := by decide
  have eCycles' : tateCohomology (C.opcycles 0) (-4) ≅ tateCohomology (C.cycles 3) 0 :=
    hr ▸ eCycles
  let eHom := eCycles'.symm ≪≫
    (tateCohomologyFunctor (-4)).mapIso (C.isoHomologyι₀.symm ≪≫ e₀) ≪≫
    (_root_.TateCohomology.isoGroupHomology (-4) 3 rfl).app _
  let eOp' : tateCohomology (C.opcycles 3) (-1) ≅ tateCohomology (C.opcycles 4) 0 := eOp
  exact ⟨eOp'.hom ≫ u ≫ eHom.hom,
    eHom.toLinearEquiv.injective.comp ((ModuleCat.mono_iff_injective u).mp hm |>.comp
      eOp'.toLinearEquiv.injective)⟩


open RegularFrame

set_option maxHeartbeats 800000 in
/-- Every annihilator of the binary simplex group's third integral homology kills
the torsion in degree three of the rotation quotient. -/
theorem nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientThirdHomology_of_deckHomology
    (n : ℕ) (hn : 4 ≤ n) (m : ℕ)
    (hm : ∀ α : groupHomology (Rep.trivial ℤ (SpinSimplexGroup n).op ℤ) 3, m • α = 0)
    (x : rotationQuotientThirdHomology n) (hx : IsOfFinAddOrder x) : m • x = 0 := by
  classical
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let Spin := realCliffordSpinGroupZero (n + 1)
  let G := (SpinSimplexGroup n).op
  let E := TopCat.of Spin
  let X := TopCat.of (SimplexRotationQuotient n)
  let : Finite (SpinSimplexGroup n) := (finite_spinSimplexGroup n).to_subtype
  let : Finite G := Finite.of_equiv _ (SpinSimplexGroup n).equivOp
  let : Fintype G := Fintype.ofFinite G
  let q : E ⟶ X := TopCat.ofHom
    ⟨(QuotientGroup.mk : Rotation n → SimplexRotationQuotient n) ∘ spinProjection n,
      continuous_quotient_mk'.comp (spinProjection n).continuous⟩
  let hq : IsQuotientCoveringMap q G := spinSimplexQuotientCovering n
  let := hq.toContinuousConstSMul
  let := hq.isCancelSMul
  let : SimplyConnectedSpace Spin := simplyConnectedSpace_realCliffordSpinGroupZero _ (by omega)
  let : PathConnectedSpace E := inferInstanceAs (PathConnectedSpace Spin)
  let C := singularChainsRep ℤ E G
  let D := (singularChains ℤ).obj E
  let F := forget₂ (Rep.{0} ℤ G) (ModuleCat.{0} ℤ)
  have hproj (i : ℕ) : Module.Projective (MonoidAlgebra ℤ G) (C.X i).ρ.asModule := by
    have h : Projective (C.X i) := inferInstanceAs (Projective ((singularChainsRep ℤ E G).X i))
    rwa [← Rep.equivalenceModuleMonoidAlgebra.map_projective_iff, ← IsProjective.iff_projective] at h
  have hc := isTwoConnected_rotationSpin n (by omega)
  have h₁ : C.ExactAt 1 := exactAt_singularChainsRep_of_isZero E 1
    (hc.isZero_singularHomology ℤ (by decide) (by decide))
  have h₂ : C.ExactAt 2 := exactAt_singularChainsRep_of_isZero E 2
    (hc.isZero_singularHomology ℤ (by decide) le_rfl)
  have h₄ : C.ExactAt 4 := exactAt_singularChainsRep_of_isZero E 4
    (isZero_spinFourthIntegralHomology (n + 1) (by omega))
  let eRep (i : ℕ) (hi : D.homology i ≅ ModuleCat.of ℤ ℤ) :
      C.homology i ≅ Rep.trivial ℤ G ℤ := by
    let top := C.homology i
    let : top.IsTrivial := isTrivial_homology_of_translations_homotopic E
      (fun g => ⟨spinDeckTranslationHomotopy n (by omega) g⟩) i
    let eModule : F.obj top ≅ ModuleCat.of ℤ ℤ := ((C.sc i).mapHomologyIso F).symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ i).mapIso (singularChainsRepForget₂Iso ℤ E G) ≪≫ hi
    exact Rep.mkIso (Representation.Equiv.mk eModule.toLinearEquiv (fun g => by
      ext u
      change eModule.toLinearEquiv (top.ρ g u) = eModule.toLinearEquiv u
      exact congrArg eModule.toLinearEquiv (Representation.isTrivial_apply top.ρ g u)))
  let Z := ModuleCat.of ℤ ℤ
  let eH₀ : ((singularChains ℤ).obj E).homology 0 ≅ Z :=
    { hom := E.singularHomology₀ε Z
      inv := singularHomology₀Section Z (X := E) (1 : Spin)
      hom_inv_id := singularHomology₀ε_singularHomology₀Section Z (X := E) (1 : Spin)
      inv_hom_id := singularHomology₀Section_singularHomology₀ε Z (X := E) (1 : Spin) }
  let e₀ := eRep 0 eH₀
  let e₃ := (nonempty_spinThirdIntegralHomologyIso (n + 1) (by omega)).some
  obtain ⟨f, hf⟩ := exists_tateNegOneOpcyclesThree_embedding_groupHomology C
    hproj h₁ h₂ h₄ e₀ (eRep 3 e₃)
  have hT (u : tateCohomology (C.opcycles 3) (-1)) : m • u = 0 :=
    hf ((map_nsmul f.hom m u).trans ((hm (f u)).trans (map_zero f.hom).symm))
  let eOp : F.obj (C.opcycles 3) ≅ D.opcycles 3 := ((C.sc 3).mapOpcyclesIso F).symm ≪≫
    HomologicalComplex.opcyclesMapIso (singularChainsRepForget₂Iso ℤ E G) 3
  have hregular (r : ℕ) (hr : r ≠ 0) :
      Function.Injective fun u : (C.opcycles 3).V => r • u := by
    have hH : Function.Injective (fun u : D.homology 3 => r • u) := by
      intro a b hab
      apply e₃.toLinearEquiv.injective
      apply nsmul_right_injective hr
      simpa only [map_nsmul] using congrArg e₃.toLinearEquiv hab
    have hX : Function.Injective (fun u : D.X ((ComplexShape.down ℕ).next 3) => r • u) := by
      let eX : D.X ((ComplexShape.down ℕ).next 3) ≃ₗ[ℤ] _ :=
        (TopCat.toSSet.obj E).chainsLinearEquivFinsupp ℤ ((ComplexShape.down ℕ).next 3)
      intro a b hab
      have he : r • eX a = r • eX b := by simpa only [map_nsmul] using congrArg eX hab
      apply eX.injective
      ext s
      exact nsmul_right_injective hr (congrArg (fun v => v s) he)
    have hOp := injective_nsmul_opcycles_of_injective_nsmul_homology D 3 r hH hX
    intro a b hab
    apply eOp.toLinearEquiv.injective
    apply hOp
    simpa only [map_nsmul] using congrArg eOp.toLinearEquiv hab
  let e := ((HomologicalComplex.homologyFunctor _ _ 3).mapIso
    (coinvariantChainsIsoBase (k := ℤ) hq)).toLinearEquiv
  obtain ⟨r, hr, hxr⟩ := hx.exists_nsmul_eq_zero
  have hx' : IsOfFinAddOrder (e.symm x) := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨r, hr, (map_nsmul e.symm r x).symm.trans ((congrArg e.symm hxr).trans (map_zero _))⟩
  have h := nsmul_eq_zero_of_isOfFinAddOrder_coinvariantHomology_of_tateNegOne C 3 m
    hregular hT (e.symm x) hx'
  exact e.symm.injective ((map_nsmul e.symm m x).trans (h.trans (map_zero _).symm))

end MetricReconstruction
