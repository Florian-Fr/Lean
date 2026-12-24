module

public import TopComb.BurnsideRing.CartanContinuousDiscrete
public import TopComb.BurnsideRing.CartanContinuousRetract
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous

/-!
# Equivariant bundles which are retracts of products with continuous representations

Let `G` be a topological group and `X` a `G`-space. A `RepresentationBundle G X` is an equivariant
complex vector bundle on `X` which is a retract of a product bundle `X × V`, where `V` is a
finite-dimensional *continuous* representation of `G`. These bundles form a full subcategory of the
category `ContinuousBundle G X` of the retracts of all product bundles, where the representations of
the abstract group `G` are used. It is closed under direct sums, tensor products and retracts.
The split Grothendieck ring of this category is studied in the file `EquivariantK`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti
open scoped MonoidalCategory Classical

namespace TopComb

open BurnsideRing BurnsideRing.ContinuousBundle

universe u v w

section Category

variable (G : Type u) [Group G] [TopologicalSpace G] (X : Type v) [TopologicalSpace X]
  [MulAction G X]

/-- The equivariant bundles which are retracts of a product `X × V` with a continuous
representation `V` of `G`. -/
def isRepresentationBundle : ObjectProperty (ContinuousBundle G X) := fun E =>
  ∃ (V : FDRep ℂ G) (i : E ⟶ (trivial G X).obj V) (r : (trivial G X).obj V ⟶ E),
    FDRep.isContinuous ℂ G V ∧ i ≫ r = 𝟙 E

variable {G X}

/-- Retracts of retracts of products are retracts of products. -/
theorem isRepresentationBundle_of_retract {E F : ContinuousBundle G X} (i : F ⟶ E) (r : E ⟶ F)
    (h : i ≫ r = 𝟙 F) (hE : isRepresentationBundle G X E) : isRepresentationBundle G X F := by
  obtain ⟨V, j, s, hV, hj⟩ := hE
  exact ⟨V, i ≫ j, s ≫ r, hV, by
    rw [Category.assoc, ← Category.assoc j, hj, Category.id_comp, h]⟩

/-- The product bundles with continuous representations. -/
theorem isRepresentationBundle_trivial {V : FDRep ℂ G} (hV : FDRep.isContinuous ℂ G V) :
    isRepresentationBundle G X ((trivial G X).obj V) :=
  ⟨V, 𝟙 _, 𝟙 _, hV, Category.id_comp _⟩

instance : (isRepresentationBundle G X).IsClosedUnderIsomorphisms where
  of_iso e h := isRepresentationBundle_of_retract e.inv e.hom e.inv_hom_id h

theorem isRepresentationBundle_biprod {E F : ContinuousBundle G X}
    (hE : isRepresentationBundle G X E) (hF : isRepresentationBundle G X F) :
    isRepresentationBundle G X (E ⊞ F) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (trivial G X)
  obtain ⟨V, i, r, hV, h⟩ := hE
  obtain ⟨W, j, s, hW, h'⟩ := hF
  refine isRepresentationBundle_of_retract (biprod.map i j ≫ ((trivial G X).mapBiprod V W).inv)
    (((trivial G X).mapBiprod V W).hom ≫ biprod.map r s) ?_
    (isRepresentationBundle_trivial (FDRep.isContinuous_biprod hV hW))
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [h, h']

theorem isRepresentationBundle_tensor {E F : ContinuousBundle G X}
    (hE : isRepresentationBundle G X E) (hF : isRepresentationBundle G X F) :
    isRepresentationBundle G X (E ⊗ F) := by
  obtain ⟨V, i, r, hV, h⟩ := hE
  obtain ⟨W, j, s, hW, h'⟩ := hF
  refine isRepresentationBundle_of_retract ((i ⊗ₘ j) ≫ (trivialTensor G X V W).inv)
    ((trivialTensor G X V W).hom ≫ (r ⊗ₘ s)) ?_
    (isRepresentationBundle_trivial (FDRep.isContinuous_tensor hV hW))
  rw [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.tensorHom_comp_tensorHom, h, h',
    MonoidalCategory.id_tensorHom_id]

instance : (isRepresentationBundle G X).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun _ _ hE hF =>
    isRepresentationBundle_biprod hE hF

instance : (isRepresentationBundle G X).ContainsZero where
  exists_zero := ⟨_, isZero_zero _, isRepresentationBundle_of_retract 0 0
    ((isZero_zero (ContinuousBundle G X)).eq_of_src _ _)
    (isRepresentationBundle_trivial FDRep.isContinuous_tensorUnit)⟩

instance : (isRepresentationBundle G X).IsMonoidal where
  prop_unit := isRepresentationBundle_trivial FDRep.isContinuous_tensorUnit
  prop_tensor _ _ := isRepresentationBundle_tensor

variable (G X)

/-- **Equivariant vector bundles** on `X` which are retracts of a product `X × V` with a continuous
representation `V`. The morphisms are the continuous equivariant maps of bundles. -/
abbrev RepresentationBundle : Type (max 1 u v) :=
  (isRepresentationBundle G X).FullSubcategory

/-- The zero morphisms of the preadditive structure. This instance has a high priority, so that the
Grothendieck ring is formed with the same zero morphisms as its ring structure. -/
@[reducible]
instance (priority := high) representationBundleHasZeroMorphisms :
    HasZeroMorphisms (RepresentationBundle G X) :=
  Preadditive.preadditiveHasZeroMorphisms

instance representationBundleHasBinaryBiproducts : HasBinaryBiproducts (RepresentationBundle G X) :=
  HasBinaryBiproducts.of_hasBinaryProducts

instance : HasZeroObject (RepresentationBundle G X) :=
  inferInstanceAs (HasZeroObject (isRepresentationBundle G X).FullSubcategory)

instance representationBundleEssentiallySmall :
    EssentiallySmall.{max 1 u v} (RepresentationBundle G X) :=
  have : EssentiallySmall.{max 1 u v} (ContinuousBundle G X) :=
    essentiallySmall_of_small_of_locallySmall _
  essentiallySmall_of_fully_faithful (isRepresentationBundle G X).ι

/-- The product bundles `X × V`. -/
def representationBundle : ContFDRep ℂ G ⥤ RepresentationBundle G X :=
  (isRepresentationBundle G X).lift ((FDRep.isContinuous ℂ G).ι ⋙ trivial G X)
    fun V => isRepresentationBundle_trivial V.property

instance : (representationBundle G X).Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _ ((trivial G X).map_add (f := f.hom) (g := g.hom))

/-- The product bundle of a tensor product. -/
def representationBundleTensor (V W : ContFDRep ℂ G) :
    (representationBundle G X).obj (V ⊗ W) ≅
      (representationBundle G X).obj V ⊗ (representationBundle G X).obj W :=
  ObjectProperty.isoMk _ (trivialTensor G X V.obj W.obj)

end Category

end TopComb
