module

public import TopComb.BurnsideRing.BundleRetract
public import TopComb.BurnsideRing.BundleRetractCharts

/-!
# Equivalence of local bundles and continuous idempotents

The local category uses the action groupoid functor for its fibres and tests
continuity of morphisms on pairs of trivializations. Taking a retract and
taking an atlas are inverse up to natural isomorphisms over the identity of
the fibre families. In particular the choice of partition of unity does not
affect the resulting equivariant K-class.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace TopComb.BurnsideRing

open Averaging

variable {G : Type} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]
  {B C : DiscreteBundle ℂ G X} {ι κ : Type*}

open CategoryTheory.Limits

namespace BundleAtlas

variable {E F : ContinuousBundle G X}
  {A : BundleAtlas E.family ι} {D : BundleAtlas F.family κ}

/-- A fibrewise isomorphism continuous in both sets of charts lifts to the retracts. -/
def isoOfLocal (ha : A.Realizes E.incl E.proj) (hd : D.Realizes F.incl F.proj)
    (e : E.family ≅ F.family) (hf : A.LocalMap D e.hom) (hg : D.LocalMap A e.inv) : E ≅ F where
  hom := ⟨e.hom, (regular_iff_localMap ha hd e.hom).mpr hf⟩
  inv := ⟨e.inv, (regular_iff_localMap hd ha e.inv).mpr hg⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

variable [Fintype G] [ContinuousConstSMul G X] [CompactSpace X] [T2Space X]

/-- The retract built from any weights is isomorphic to any other presentation
realizing the given atlas, by the identity on each fibre. -/
def weightsIso (ha : A.Realizes E.incl E.proj) (W : A.Weights) :
    W.equivariant ≅ E :=
  isoOfLocal W.realizes ha (Iso.refl E.family) A.localMap_id A.localMap_id

theorem kClass_of_realizes (ha : A.Realizes E.incl E.proj) :
    A.kClass = SplitK0.of E :=
  SplitK0.of_congr (weightsIso ha A.weights)

theorem kClass_congr {A : BundleAtlas B ι} {D : BundleAtlas C κ} (e : B ≅ C)
    (hf : A.LocalMap D e.hom) (hg : D.LocalMap A e.inv) : A.kClass = D.kClass :=
  SplitK0.of_congr (isoOfLocal (E := A.equivariant) (F := D.equivariant)
    A.realizes_equivariant D.realizes_equivariant e hf hg)

end BundleAtlas

universe u

/-- A locally trivial complex equivariant bundle. Morphisms are tested in charts. -/
structure AtlasBundle (G : Type) [Group G] (X : Type u) [TopologicalSpace X] [MulAction G X] where
  family : DiscreteBundle ℂ G X
  index : Type u
  atlas : BundleAtlas family index

namespace AtlasBundle

variable {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
  [Fintype G] [ContinuousConstSMul G Y] [CompactSpace Y] [T2Space Y]

/-- Fibrewise addition preserves continuity in charts. -/
def homGroup (P Q : AtlasBundle G Y) : AddSubgroup (P.family ⟶ Q.family) where
  carrier := {f | P.atlas.LocalMap Q.atlas f}
  zero_mem' := (P.atlas.regular_equivariant_iff Q.atlas 0).mp
    (show (0 : P.atlas.equivariant ⟶ Q.atlas.equivariant).val ∈
      ContinuousBundle.homGroup P.atlas.equivariant Q.atlas.equivariant from
        (0 : P.atlas.equivariant ⟶ Q.atlas.equivariant).property)
  add_mem' := by
    intro f g hf hg
    let s := ContinuousBundle.homGroup P.atlas.equivariant Q.atlas.equivariant
    exact (P.atlas.regular_equivariant_iff Q.atlas (f + g)).mp
      (s.add_mem ((P.atlas.regular_equivariant_iff Q.atlas f).mpr hf)
        ((P.atlas.regular_equivariant_iff Q.atlas g).mpr hg))
  neg_mem' := by
    intro f hf
    let s := ContinuousBundle.homGroup P.atlas.equivariant Q.atlas.equivariant
    exact (P.atlas.regular_equivariant_iff Q.atlas (-f)).mp
      (s.neg_mem ((P.atlas.regular_equivariant_iff Q.atlas f).mpr hf))

instance : Category (AtlasBundle G Y) where
  Hom P Q := ↥(homGroup P Q)
  id P := ⟨𝟙 _, P.atlas.localMap_id⟩
  comp {P Q R} f g := by
    let a := (P.atlas.homEquiv Q.atlas).symm f
    let b := (Q.atlas.homEquiv R.atlas).symm g
    exact P.atlas.homEquiv R.atlas (a ≫ b)
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

instance : Preadditive (AtlasBundle G Y) where
  homGroup P Q := inferInstanceAs (AddCommGroup ↥(homGroup P Q))
  add_comp _ _ _ f g h := Subtype.ext (Preadditive.add_comp _ _ _ f.val g.val h.val)
  comp_add _ _ _ f g h := Subtype.ext (Preadditive.comp_add _ _ _ f.val g.val h.val)

variable (G Y)

/-- Realize local bundles by continuous equivariant projections. -/
def toRetract : AtlasBundle G Y ⥤ ContinuousBundle G Y where
  obj P := P.atlas.equivariant
  map {P Q} f := (P.atlas.homEquiv Q.atlas).symm f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Use the comparison matrices of an equivariant projection to construct an atlas. -/
def fromRetract : ContinuousBundle G Y ⥤ AtlasBundle G Y where
  obj E := ⟨E.family, Y, E.atlas⟩
  map {E F} f := ⟨f.val,
    (BundleAtlas.regular_iff_localMap E.realizes_atlas F.realizes_atlas f.val).mp f.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (toRetract G Y).Additive where
  map_add := rfl

instance : (fromRetract G Y).Additive where
  map_add := rfl

instance : (toRetract G Y).Faithful where
  map_injective {P Q} _ _ h := (P.atlas.homEquiv Q.atlas).symm.injective h

instance : (toRetract G Y).Full where
  map_surjective {P Q} f := ⟨P.atlas.homEquiv Q.atlas f, rfl⟩

/-- Both conversions preserve the underlying bundle. -/
def roundTrip (E : ContinuousBundle G Y) :
    (toRetract G Y).obj ((fromRetract G Y).obj E) ≅ E :=
  BundleAtlas.weightsIso E.realizes_atlas E.atlas.weights

def unitComponent (P : AtlasBundle G Y) :
    P ≅ (fromRetract G Y).obj ((toRetract G Y).obj P) where
  hom := P.atlas.homEquiv P.atlas.equivariant.atlas (roundTrip G Y P.atlas.equivariant).inv
  inv := P.atlas.equivariant.atlas.homEquiv P.atlas (roundTrip G Y P.atlas.equivariant).hom
  hom_inv_id := Subtype.ext (Category.id_comp (𝟙 P.family))
  inv_hom_id := Subtype.ext (Category.id_comp (𝟙 P.family))

def unitIso : 𝟭 (AtlasBundle G Y) ≅ toRetract G Y ⋙ fromRetract G Y :=
  NatIso.ofComponents (unitComponent G Y) (by
    intro P Q f
    exact Subtype.ext ((Category.comp_id f.val).trans (Category.id_comp f.val).symm))

def counitIso : fromRetract G Y ⋙ toRetract G Y ≅ 𝟭 (ContinuousBundle G Y) :=
  NatIso.ofComponents (roundTrip G Y) (by
    intro E F f
    exact Subtype.ext ((Category.comp_id f.val).trans (Category.id_comp f.val).symm))

/-- The local and retract models of complex equivariant bundles are equivalent. -/
def equivalence : AtlasBundle G Y ≌ ContinuousBundle G Y :=
  CategoryTheory.Equivalence.mk _ _ (unitIso G Y) (counitIso G Y)

instance : (toRetract G Y).IsEquivalence where
  essSurj := ⟨fun E => ⟨(fromRetract G Y).obj E, ⟨roundTrip G Y E⟩⟩⟩

instance : HasBinaryBiproducts (AtlasBundle G Y) := by
  have : HasBinaryProducts (AtlasBundle G Y) :=
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (toRetract G Y)
  exact HasBinaryBiproducts.of_hasBinaryProducts

end AtlasBundle
end TopComb.BurnsideRing
