module

public import TopComb.Algebra.CategoryModules.Induction
public import Mathlib.RepresentationTheory.Induced
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Category.ULift

/-!
# Induction over groups as one-object categories

For a group homomorphism `φ : G →* H`, induction of right modules over the one-object categories
of `G` and `H` agrees with induction of representations (T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, Example I(11.10), p. 80). We convert a right action to a left action by
inversion. The comparison is natural in the module by uniqueness of left adjoints.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace TopComb

variable (R G : Type u) [CommRing R] [Group G]

/-- Right modules over the category of a group, as representations via `g • m = m g⁻¹`. -/
def rightModuleRep : ((AsSmall.{0} (SingleObj G))ᵒᵖ ⥤ ModuleCat.{u} R) ≌ Rep.{u} R G :=
  (((Groupoid.invEquivalence (SingleObj G)).trans (AsSmall.equiv.op)).symm.congrLeft
    (E := ModuleCat.{u} R)).trans
    ((Action.functorCategoryEquivalence (ModuleCat.{u} R) G).symm.trans
      (Rep.repIsoAction R G).symm)

variable {G} {H : Type u} [Group H] (φ : G →* H)

/-- The functor of one-object categories associated to a group homomorphism. We use
`AsSmall` to place the objects in the same universe as the morphisms. -/
abbrev groupCategoryMap : AsSmall.{0} (SingleObj G) ⥤ AsSmall.{0} (SingleObj H) :=
  AsSmall.down ⋙ φ.toFunctor ⋙ AsSmall.up

/-- Restricting a representation then converting to a right module gives the same right
module as converting first and restricting along the functor associated to `φ`. -/
def groupRestrictionIso :
    Rep.resFunctor φ ⋙ (rightModuleRep R G).inverse ≅
      (rightModuleRep R H).inverse ⋙ restrictionFunctor R (groupCategoryMap φ) :=
  NatIso.ofComponents (fun A =>
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro x y f
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun m => ?_
      change A.ρ (φ (f.unop.down : G)⁻¹) m = A.ρ ((φ f.unop.down)⁻¹) m
      rw [map_inv])) (by
        intro A B f
        ext x m
        rfl)

/-- **Induction for groups** (tom Dieck, *Transformation Groups*, I(11.10)). The categorical
induction `M ⊗_G R H` corresponds naturally to group induction along `φ`. -/
def groupInductionIso :
    inductionFunctor R (groupCategoryMap φ) ⋙ (rightModuleRep R H).functor ≅
      (rightModuleRep R G).functor ⋙ Rep.indFunctor R φ :=
  ((indAdjunction (groupCategoryMap φ)).comp (rightModuleRep R H).toAdjunction).leftAdjointUniq
    (((rightModuleRep R G).toAdjunction.comp (Rep.indResAdjunction R φ)).ofNatIsoRight
      (groupRestrictionIso R φ))

variable {R} (M : (AsSmall.{0} (SingleObj G))ᵒᵖ ⥤ ModuleCat.{u} R)

/-- The single object in the one-object category associated to a group. -/
abbrev groupPoint (G : Type u) [Group G] : AsSmall.{0} (SingleObj G) :=
  AsSmall.up.obj (SingleObj.star G)

private theorem unit_apply (m : M.obj (op (groupPoint G))) :
    (((rightModuleRep R G).toAdjunction.unit.app M).app (op (groupPoint G))) m = m := by
  simp [rightModuleRep, Equivalence.unit, Groupoid.invEquivalence, AsSmall.equiv]
  change M.map (𝟙 _) m = m
  rw [M.map_id]
  rfl

/-- The tensor `m ⊗ h` in the categorical induction of a group module. -/
def groupInductionTensor (m : M.obj (op (groupPoint G))) (h : H) :
    ((inductionFunctor R (groupCategoryMap φ)).obj M).obj (op (groupPoint H)) :=
  CatTensor.bimoduleMk M (indBimodule R (groupCategoryMap φ)) (op (groupPoint H))
    (groupPoint G) m (Finsupp.single ⟨h⟩ 1)

-- The two composite adjunctions have the same unit on the coefficient of 1.
set_option maxRecDepth 2000 in
private theorem groupInductionIso_one (m : M.obj (op (groupPoint G))) :
    ((groupInductionIso R φ).hom.app M).hom (groupInductionTensor φ M m 1) =
      Representation.IndV.mk φ ((rightModuleRep R G).functor.obj M).ρ 1 m := by
  have hu := Adjunction.unit_leftAdjointUniq_hom_app
    ((indAdjunction (R := R) (groupCategoryMap φ)).comp (rightModuleRep R H).toAdjunction)
    (((rightModuleRep R G).toAdjunction.comp (Rep.indResAdjunction R φ)).ofNatIsoRight
      (groupRestrictionIso R φ)) M
  rw [Adjunction.comp_unit_app, Adjunction.ofNatIsoRight_unit, NatTrans.comp_app,
    Adjunction.comp_unit_app] at hu
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app hu (op (groupPoint G))) m
  let N := (inductionFunctor R (groupCategoryMap φ)).obj M
  change ((groupInductionIso R φ).hom.app M).hom
      ((((rightModuleRep R H).toAdjunction.unit.app N).app (op (groupPoint H)))
        (groupInductionTensor φ M m 1)) =
    Representation.IndV.mk φ ((rightModuleRep R G).functor.obj M).ρ 1
      ((((rightModuleRep R G).toAdjunction.unit.app M).app (op (groupPoint G))) m) at eq
  rw [unit_apply, unit_apply] at eq
  exact eq

/-- The associated left action acts by the inverse on the right. -/
theorem rightModuleRep_apply (g : G) (m : M.obj (op (groupPoint G))) :
    ((rightModuleRep R G).functor.obj M).ρ g m =
      M.map (show groupPoint G ⟶ groupPoint G from ⟨g⁻¹⟩).op m :=
  rfl

/-- The group ring relation `(m g) ⊗ h = m ⊗ (φ(g) h)` on the group basis. -/
theorem groupInductionTensor_balanced (g : G) (m : M.obj (op (groupPoint G))) (h : H) :
    groupInductionTensor φ M (M.map (show groupPoint G ⟶ groupPoint G from ⟨g⟩).op m) h =
      groupInductionTensor φ M m (φ g * h) := by
  unfold groupInductionTensor
  refine (CatTensor.bimoduleMk_balanced M (indBimodule R (groupCategoryMap φ))
    (op (groupPoint H)) (show groupPoint G ⟶ groupPoint G from ⟨g⟩) m
    (Finsupp.single ⟨h⟩ 1)).trans ?_
  change CatTensor.bimoduleMk M (indBimodule R (groupCategoryMap φ)) (op (groupPoint H))
    (groupPoint G) m ((Finsupp.lmapDomain R R fun f : groupPoint H ⟶ groupPoint H =>
      f ≫ (show groupPoint H ⟶ groupPoint H from ⟨φ g⟩)) (Finsupp.single ⟨h⟩ 1)) = _
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

/-- The right `H`-action on the categorical tensor is right multiplication on the last factor. -/
theorem groupInductionTensor_mul (m : M.obj (op (groupPoint G))) (h k : H) :
    ((inductionFunctor R (groupCategoryMap φ)).obj M).map
      (show groupPoint H ⟶ groupPoint H from ⟨k⟩).op (groupInductionTensor φ M m h) =
        groupInductionTensor φ M m (h * k) := by
  unfold groupInductionTensor
  refine (CatTensor.bimodule_map_mk M (indBimodule R (groupCategoryMap φ))
    (show groupPoint H ⟶ groupPoint H from ⟨k⟩).op (groupPoint G) m (Finsupp.single ⟨h⟩ 1)).trans ?_
  change CatTensor.bimoduleMk M (indBimodule R (groupCategoryMap φ)) (op (groupPoint H))
    (groupPoint G) m ((Finsupp.lmapDomain R R fun f : groupPoint H ⟶ groupPoint H =>
      (show groupPoint H ⟶ groupPoint H from ⟨k⟩) ≫ f) (Finsupp.single ⟨h⟩ 1)) = _
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

/-- The comparison sends `m ⊗ h` to the class of `h ⊗ m` in Mathlib's coinvariants model. -/
theorem groupInductionIso_tensor (m : M.obj (op (groupPoint G))) (h : H) :
    ((groupInductionIso R φ).hom.app M).hom (groupInductionTensor φ M m h) =
      Representation.IndV.mk φ ((rightModuleRep R G).functor.obj M).ρ h m := by
  have hh := Rep.hom_comm_apply ((groupInductionIso R φ).hom.app M)
    h⁻¹ (groupInductionTensor φ M m 1)
  change ((groupInductionIso R φ).hom.app M).hom
    (((rightModuleRep R H).functor.obj ((inductionFunctor R (groupCategoryMap φ)).obj M)).ρ h⁻¹
      (groupInductionTensor φ M m 1)) = _ at hh
  rw [rightModuleRep_apply, inv_inv, groupInductionTensor_mul, one_mul] at hh
  refine hh.trans ?_
  rw [groupInductionIso_one]
  exact (Representation.ind_mk φ ((rightModuleRep R G).functor.obj M).ρ h⁻¹ 1 m).trans (by
    rw [inv_inv, one_mul])

end TopComb
