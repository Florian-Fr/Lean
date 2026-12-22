module

public import TopComb.BurnsideRing.CartanContinuousTensor

/-!
# The symmetric monoidal category of equivariant bundles

Transport the coherence identities from the category of equivariant families.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti
open scoped MonoidalCategory Classical

namespace TopComb.BurnsideRing

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]

namespace ContinuousBundle

open MonoidalCategory

def tensorWhiskerLeft (E : ContinuousBundle G X) {F H : ContinuousBundle G X} (f : F ⟶ H) :
    tensor E F ⟶ tensor E H :=
  ⟨E.family ◁ f.val, by
    rw [← id_tensorHom]
    exact (tensorMap (𝟙 E) f).property⟩

def tensorWhiskerRight {E F : ContinuousBundle G X} (f : E ⟶ F) (H : ContinuousBundle G X) :
    tensor E H ⟶ tensor F H :=
  ⟨f.val ▷ H.family, by
    rw [← tensorHom_id]
    exact (tensorMap f (𝟙 H)).property⟩

instance : MonoidalCategoryStruct (ContinuousBundle G X) where
  tensorObj := tensor
  whiskerLeft := tensorWhiskerLeft
  whiskerRight := tensorWhiskerRight
  tensorHom := tensorMap
  tensorUnit := (trivial G X).obj (𝟙_ _)
  associator := tensorAssoc
  leftUnitor := tensorLeft
  rightUnitor := tensorRight

section

variable {C : Type*} [Category* C] [MonoidalCategory C]

lemma tensorAssoc_refl (U V W : C) :
    (α_ U V W).hom =
      (((Iso.refl ((U ⊗ V) ⊗ W)).symm ≪≫ ((Iso.refl (U ⊗ V)).symm ⊗ᵢ .refl W))
        ≪≫ α_ U V W ≪≫ ((Iso.refl U ⊗ᵢ Iso.refl (V ⊗ W)) ≪≫
          Iso.refl (U ⊗ (V ⊗ W)))).hom := by simp

lemma tensorLeft_refl (U : C) :
    (λ_ U).hom = (((Iso.refl (𝟙_ C ⊗ U)).symm ≪≫
      ((Iso.refl (𝟙_ C)).symm ⊗ᵢ .refl U)) ≪≫ λ_ U).hom := by simp

lemma tensorRight_refl (U : C) :
    (ρ_ U).hom = (((Iso.refl (U ⊗ 𝟙_ C)).symm ≪≫
      (.refl U ⊗ᵢ (Iso.refl (𝟙_ C)).symm)) ≪≫ ρ_ U).hom := by simp

end

def inducingData : Monoidal.InducingFunctorData (forget G X) where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  associator_eq E F H := tensorAssoc_refl E.family F.family H.family
  leftUnitor_eq E := tensorLeft_refl E.family
  rightUnitor_eq E := tensorRight_refl E.family

instance : MonoidalCategory (ContinuousBundle G X) :=
  Monoidal.induced (forget G X) inducingData

instance : (forget G X).Monoidal :=
  Monoidal.fromInducedMonoidal (forget G X) inducingData

instance : BraidedCategory (ContinuousBundle G X) where
  braiding := tensorComm
  braiding_naturality_right E _ _ f := Subtype.ext
    (BraidedCategory.braiding_naturality_right E.family f.val)
  braiding_naturality_left f E := Subtype.ext
    (BraidedCategory.braiding_naturality_left f.val E.family)
  hexagon_forward E F H := Subtype.ext (BraidedCategory.hexagon_forward E.family F.family H.family)
  hexagon_reverse E F H := Subtype.ext (BraidedCategory.hexagon_reverse E.family F.family H.family)

instance : SymmetricCategory (ContinuousBundle G X) where
  symmetry E F := Subtype.ext (SymmetricCategory.symmetry E.family F.family)

instance : MonoidalPreadditive (ContinuousBundle G X) where
  whiskerLeft_zero := by
    intro E F H
    exact Subtype.ext (MonoidalPreadditive.whiskerLeft_zero
      (X := E.family) (Y := F.family) (Z := H.family))
  zero_whiskerRight := by
    intro E F H
    exact Subtype.ext (MonoidalPreadditive.zero_whiskerRight
      (X := E.family) (Y := F.family) (Z := H.family))
  whiskerLeft_add := by
    intro E F H f g
    exact Subtype.ext (MonoidalPreadditive.whiskerLeft_add (X := E.family) f.val g.val)
  add_whiskerRight := by
    intro E F H f g
    exact Subtype.ext (MonoidalPreadditive.add_whiskerRight (X := E.family) f.val g.val)

end ContinuousBundle

end TopComb.BurnsideRing
