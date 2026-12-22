module

public import TopComb.BurnsideRing.CartanContinuousMatrix

/-!
# Equivariant bundles presented as continuous retracts

Present an equivariant vector bundle as a retract of a product bundle with
finite-dimensional representation fibre. The underlying equivariant family
carries the topology induced by its inclusion. The idempotent on the ambient
bundle must vary continuously. Morphisms are equivariant families of linear
maps whose extensions between the ambient bundles are continuous.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti
open scoped MonoidalCategory Classical

namespace TopComb.BurnsideRing

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]

/-- The morphism between two product bundles is continuous on the fibres. -/
def Regular {V W : FDRep ℂ G} (f : (fromPointBundle ℂ G X).obj V ⟶
    (fromPointBundle ℂ G X).obj W) : Prop :=
  MatrixContinuous (V := V.V ⟶ W.V) (fun x : X => f.app x)

namespace Regular

variable {V W Z : FDRep ℂ G} {f g : (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj W}

theorem add (hf : Regular f) (hg : Regular g) : Regular (f + g) :=
  by unfold Regular at *; exact MatrixContinuous.add hf hg

theorem neg (hf : Regular f) : Regular (-f) := by unfold Regular at *; exact MatrixContinuous.neg hf

theorem zero : Regular (0 : (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj W) :=
  MatrixContinuous.const (0 : V.V ⟶ W.V)

theorem comp (hf : Regular f) {h : (fromPointBundle ℂ G X).obj W ⟶ (fromPointBundle ℂ G X).obj Z} (hh : Regular h) :
    Regular (f ≫ h) := by unfold Regular at *; exact MatrixContinuous.comp hf hh

theorem constant (h : V ⟶ W) : Regular ((fromPointBundle ℂ G X).map h) := MatrixContinuous.const h.hom

end Regular

/-- A presentation of a finite-rank complex G-bundle by a continuous
equivariant idempotent on the product with a representation. -/
structure ContinuousBundle (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] where
  /-- The underlying equivariant family of finite-dimensional vector spaces. -/
  family : DiscreteBundle ℂ G X
  /-- The ambient representation. -/
  ambient : FDRep ℂ G
  /-- Fibrewise embedding into the product bundle. -/
  incl : family ⟶ (fromPointBundle ℂ G X).obj ambient
  /-- Fibrewise projection onto the bundle. -/
  proj : (fromPointBundle ℂ G X).obj ambient ⟶ family
  retract : incl ≫ proj = 𝟙 family
  regular : Regular (proj ≫ incl)

namespace ContinuousBundle

attribute [reassoc (attr := simp)] retract

variable (E F H : ContinuousBundle G X)

/-- Idempotence of the matrix family presenting the bundle. -/
theorem idempotent : (E.proj ≫ E.incl) ≫ (E.proj ≫ E.incl) = E.proj ≫ E.incl := by simp

/-- The continuous maps form a subgroup of the additive group of all
equivariant families of linear maps. -/
def homGroup : AddSubgroup (E.family ⟶ F.family) where
  carrier := {f | Regular (E.proj ≫ f ≫ F.incl)}
  add_mem' := by
    intro f g hf hg
    change Regular (E.proj ≫ (f + g) ≫ F.incl)
    rw [Preadditive.add_comp, Preadditive.comp_add]
    exact Regular.add hf hg
  zero_mem' := by
    change Regular (E.proj ≫ 0 ≫ F.incl)
    rw [zero_comp, comp_zero]
    exact Regular.zero
  neg_mem' := by
    intro f hf
    change Regular (E.proj ≫ (-f) ≫ F.incl)
    rw [Preadditive.neg_comp, Preadditive.comp_neg]
    exact Regular.neg hf

instance : Category (ContinuousBundle G X) where
  Hom E F := ↥(homGroup E F)
  id E := ⟨𝟙 _, by
    change Regular (E.proj ≫ 𝟙 _ ≫ E.incl)
    rw [Category.id_comp]
    exact E.regular⟩
  comp {E F H} f g := ⟨f.val ≫ g.val, by
    have hf : Regular (E.proj ≫ f.val ≫ F.incl) := f.property
    have hg : Regular (F.proj ≫ g.val ≫ H.incl) := g.property
    change Regular (E.proj ≫ (f.val ≫ g.val) ≫ H.incl)
    simpa only [Category.assoc, retract_assoc] using Regular.comp hf hg⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

instance : Preadditive (ContinuousBundle G X) where
  homGroup E F := inferInstanceAs (AddCommGroup ↥(homGroup E F))
  add_comp _ _ _ f g h := Subtype.ext (Preadditive.add_comp _ _ _ f.val g.val h.val)
  comp_add _ _ _ f g h := Subtype.ext (Preadditive.comp_add _ _ _ f.val g.val h.val)

variable (G X)

/-- Forget topology and the chosen ambient representation. -/
def forget : ContinuousBundle G X ⥤ DiscreteBundle ℂ G X where
  obj E := E.family
  map f := f.val

instance : (forget G X).Faithful where
  map_injective h := Subtype.ext h

instance : (forget G X).Additive where
  map_add := rfl

/-- Product bundles with a given representation fibre. -/
def trivial : FDRep ℂ G ⥤ ContinuousBundle G X where
  obj V := {
    family := (fromPointBundle ℂ G X).obj V
    ambient := V
    incl := 𝟙 _
    proj := 𝟙 _
    retract := Category.id_comp _
    regular := by rw [Category.id_comp]; exact MatrixContinuous.const (𝟙 V.V) }
  map f := ⟨(fromPointBundle ℂ G X).map f, MatrixContinuous.const (𝟙 _ ≫ f.hom ≫ 𝟙 _)⟩
  map_id V := Subtype.ext ((fromPointBundle ℂ G X).map_id V)
  map_comp f g := Subtype.ext ((fromPointBundle ℂ G X).map_comp f g)

instance : (trivial G X).Additive where
  map_add := Subtype.ext ((fromPointBundle ℂ G X).map_add)

end ContinuousBundle

end TopComb.BurnsideRing
