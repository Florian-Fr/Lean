module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.CategoryTheory.Sums.Basic
public import Mathlib.Order.Category.PartOrd
public import Mathlib.Order.Extension.Linear

/-!
# Acyclic categories

A category is *acyclic* if every endomorphism is an identity and arrows `x ⟶ y` and `y ⟶ x` exist
only for `x = y` (D. Kozlov, *Combinatorial Algebraic Topology*, Section 10.1). Acyclic categories
generalize posets, with more than one morphism allowed between two objects. Categories are
arbitrary: neither smallness in a fixed universe nor finiteness is assumed.

**Direction.** The objects are ordered by `x ≤ y` if and only if there is an arrow `x ⟶ y`. This is
Mathlib's convention for the category of a preorder; the book uses the opposite order.

## Main definitions and results

* `TopComb.IsAcyclicCat`: acyclic categories; `isAcyclicCat_iff_identities` is the definition of the
  book, `isAcyclicCat_iff_skeletal` a third form.
* Posets, opposite categories, products, disjoint unions, full subcategories, over and under
  categories are acyclic.
* `TopComb.AcyclicCat.functor_eq_of_iso`: isomorphic functors to an acyclic category are equal, so
  that an equivalence of acyclic categories is an isomorphism (`isIso_of_isEquivalence`).
* `TopComb.AcyclicCat.Objects`: the poset of the objects, with the universal functor
  `toObjects : C ⥤ Objects C`; it is an isomorphism if and only if `C` is thin
  (`isIso_toObjects_iff`).
* `TopComb.AcyclicCat.IsLinearExtension`: linear extensions; they exist
  (`exists_isLinearExtension`), and a category with a linear extension and without nontrivial
  endomorphisms is acyclic (`IsLinearExtension.isAcyclicCat`).
* `TopComb.AcyclicCat.Indecomposable`: indecomposable arrows; for posets these are the covering
  relations (`indecomposable_homOfLE_iff`).
* `TopComb.AcyclicCat.isThin_of_hasBinaryProducts`: an acyclic category with binary products is a
  poset.
-/

@[expose] public section

open CategoryTheory

universe w v u v' u'

namespace TopComb

/-- A category is **acyclic** if every arrow from an object to itself is an identity, and arrows
`x ⟶ y` and `y ⟶ x` exist only if `x = y`. -/
class IsAcyclicCat (C : Type u) [Category.{v} C] : Prop where
  /-- Every endomorphism is an identity. -/
  end_eq_id {x : C} (f : x ⟶ x) : f = 𝟙 x
  /-- Objects with arrows in both directions are equal. -/
  obj_eq {x y : C} (f : x ⟶ y) (g : y ⟶ x) : x = y

namespace AcyclicCat

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

section Basic

/-- In an acyclic category there is at most one endomorphism of an object. -/
instance [IsAcyclicCat C] (x : C) : Subsingleton (x ⟶ x) :=
  ⟨fun f g => (IsAcyclicCat.end_eq_id f).trans (IsAcyclicCat.end_eq_id g).symm⟩

/-- An arrow between equal objects of an acyclic category is the canonical one. -/
theorem eq_eqToHom [IsAcyclicCat C] {x y : C} (h : x = y) (f : x ⟶ y) : f = eqToHom h := by
  subst h
  exact IsAcyclicCat.end_eq_id f

/-- An arrow of an acyclic category is an identity if and only if its source is its target. -/
theorem identities_iff [IsAcyclicCat C] {x y : C} (f : x ⟶ y) :
    MorphismProperty.identities C f ↔ x = y := by
  constructor
  · rintro ⟨_⟩
    rfl
  · rintro rfl
    rw [IsAcyclicCat.end_eq_id f]
    exact ⟨x⟩

/-- An arrow is an identity if and only if its source is its target and it is the canonical arrow
between them. -/
theorem identities_iff_eqToHom {x y : C} (f : x ⟶ y) :
    MorphismProperty.identities C f ↔ ∃ h : x = y, f = eqToHom h := by
  constructor
  · rintro ⟨_⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨x⟩

/-- An acyclic category is skeletal: isomorphic objects are equal. -/
theorem skeletal [IsAcyclicCat C] : Skeletal C :=
  fun _ _ ⟨e⟩ => IsAcyclicCat.obj_eq e.hom e.inv

/-- A category is acyclic if and only if it is skeletal and every endomorphism is an identity. -/
theorem isAcyclicCat_iff_skeletal :
    IsAcyclicCat C ↔ Skeletal C ∧ ∀ ⦃x : C⦄ (f : x ⟶ x), f = 𝟙 x := by
  refine ⟨fun _ => ⟨skeletal, fun _ f => IsAcyclicCat.end_eq_id f⟩, fun h => ⟨fun f => h.2 f, ?_⟩⟩
  exact fun f g => h.1 ⟨⟨f, g, h.2 _, h.2 _⟩⟩

/-- The definition of the book: a category is acyclic if and only if only identity arrows have
inverses, and every arrow from an object to itself is an identity. -/
theorem isAcyclicCat_iff_identities :
    IsAcyclicCat C ↔ (∀ ⦃x y : C⦄ (f : x ⟶ y), IsIso f → MorphismProperty.identities C f) ∧
      ∀ ⦃x : C⦄ (f : x ⟶ x), f = 𝟙 x := by
  constructor
  · exact fun _ => ⟨fun x y f _ => (identities_iff f).2 (IsAcyclicCat.obj_eq f (inv f)),
      fun _ f => IsAcyclicCat.end_eq_id f⟩
  · refine fun h => isAcyclicCat_iff_skeletal.2 ⟨fun x y ⟨e⟩ => ?_, h.2⟩
    exact ((identities_iff_eqToHom _).1 (h.1 e.hom inferInstance)).1

/-- A category is acyclic if and only if for distinct objects `x`, `y` at most one of the sets of
arrows `x ⟶ y`, `y ⟶ x` is nonempty, and `𝟙 x` is the only arrow `x ⟶ x` for every `x`. -/
theorem isAcyclicCat_iff_ne :
    IsAcyclicCat C ↔ (∀ x y : C, x ≠ y → ¬ (Nonempty (x ⟶ y) ∧ Nonempty (y ⟶ x))) ∧
      ∀ x : C, (Set.univ : Set (x ⟶ x)) = {𝟙 x} := by
  constructor
  · exact fun _ => ⟨fun x y hxy ⟨⟨f⟩, ⟨g⟩⟩ => hxy (IsAcyclicCat.obj_eq f g),
      fun x => (Set.eq_singleton_iff_unique_mem.2
        ⟨Set.mem_univ _, fun f _ => IsAcyclicCat.end_eq_id f⟩)⟩
  · refine fun h => ⟨fun {x} f => ?_, fun {x y} f g => ?_⟩
    · exact (Set.ext_iff.1 (h.2 x) f).1 (Set.mem_univ _)
    · by_contra hxy
      exact h.1 x y hxy ⟨⟨f⟩, ⟨g⟩⟩

/-- A category with a faithful functor to an acyclic category is acyclic if the functor is injective
on isomorphic objects. -/
theorem isAcyclicCat_of_faithful [IsAcyclicCat D] (F : C ⥤ D) [F.Faithful]
    (h : ∀ ⦃x y : C⦄ (_ : x ⟶ y) (_ : y ⟶ x), F.obj x = F.obj y → x = y) : IsAcyclicCat C where
  end_eq_id _ := F.map_injective (Subsingleton.elim _ _)
  obj_eq f g := h f g (IsAcyclicCat.obj_eq (F.map f) (F.map g))

end Basic

section Instances

/-- A partially ordered set is an acyclic category; there is an arrow `x ⟶ y` if and only if
`x ≤ y`. -/
instance instOfPartialOrder {P : Type*} [PartialOrder P] : IsAcyclicCat P where
  end_eq_id _ := Subsingleton.elim _ _
  obj_eq f g := le_antisymm (leOfHom f) (leOfHom g)

instance (α : Type*) : IsAcyclicCat (Discrete α) where
  end_eq_id _ := Subsingleton.elim _ _
  obj_eq f _ := Discrete.ext (Discrete.eq_of_hom f)

/-- The opposite of an acyclic category is acyclic. -/
instance [IsAcyclicCat C] : IsAcyclicCat Cᵒᵖ where
  end_eq_id f := Quiver.Hom.unop_inj (IsAcyclicCat.end_eq_id f.unop)
  obj_eq f g := Opposite.unop_injective (IsAcyclicCat.obj_eq g.unop f.unop)

/-- The product of two acyclic categories is acyclic. -/
instance [IsAcyclicCat C] [IsAcyclicCat D] : IsAcyclicCat (C × D) where
  end_eq_id f := Prod.ext (IsAcyclicCat.end_eq_id f.1) (IsAcyclicCat.end_eq_id f.2)
  obj_eq f g := Prod.ext (IsAcyclicCat.obj_eq f.1 g.1) (IsAcyclicCat.obj_eq f.2 g.2)

/-- The disjoint union of two acyclic categories is acyclic. -/
instance [IsAcyclicCat C] [IsAcyclicCat D] : IsAcyclicCat (C ⊕ D) where
  end_eq_id {x} f := by
    suffices h : ∀ {a b : C ⊕ D} (f : a ⟶ b) (e : a = b), f = eqToHom e from h f rfl
    intro a b f e
    cases f with
    | inl x y f =>
      obtain rfl : x = y := Sum.inl_injective e
      rw [IsAcyclicCat.end_eq_id f]
      exact (Sum.inl_ C D).map_id x
    | inr x y f =>
      obtain rfl : x = y := Sum.inr_injective e
      rw [IsAcyclicCat.end_eq_id f]
      exact (Sum.inr_ C D).map_id x
  obj_eq f g := by
    cases f with
    | inl x y f => cases g with | inl _ _ g => rw [IsAcyclicCat.obj_eq f g]
    | inr x y f => cases g with | inr _ _ g => rw [IsAcyclicCat.obj_eq f g]

/-- A full subcategory of an acyclic category is acyclic. -/
instance [IsAcyclicCat C] (P : ObjectProperty C) : IsAcyclicCat P.FullSubcategory where
  end_eq_id f := ObjectProperty.hom_ext _ (IsAcyclicCat.end_eq_id f.hom)
  obj_eq f g := ObjectProperty.FullSubcategory.ext (IsAcyclicCat.obj_eq f.hom g.hom)

/-- The category of arrows to an object of an acyclic category is acyclic. -/
instance [IsAcyclicCat C] (x : C) : IsAcyclicCat (Over x) where
  end_eq_id f := Over.OverMorphism.ext (IsAcyclicCat.end_eq_id f.left)
  obj_eq {a b} f g := by
    obtain ⟨a, ⟨⟨⟩⟩, p⟩ := a
    obtain ⟨b, ⟨⟨⟩⟩, q⟩ := b
    obtain rfl : a = b := IsAcyclicCat.obj_eq f.left g.left
    have h : f.left = 𝟙 _ := IsAcyclicCat.end_eq_id f.left
    have h' := Over.w f
    rw [h] at h'
    obtain rfl : q = p := by simpa using h'
    rfl

/-- The category of arrows from an object of an acyclic category is acyclic. -/
instance [IsAcyclicCat C] (x : C) : IsAcyclicCat (Under x) where
  end_eq_id f := Under.UnderMorphism.ext (IsAcyclicCat.end_eq_id f.right)
  obj_eq {a b} f g := by
    obtain ⟨⟨⟨⟩⟩, a, p⟩ := a
    obtain ⟨⟨⟨⟩⟩, b, q⟩ := b
    obtain rfl : a = b := IsAcyclicCat.obj_eq f.right g.right
    have h : f.right = 𝟙 _ := IsAcyclicCat.end_eq_id f.right
    have h' := Under.w f
    rw [h] at h'
    obtain rfl : p = q := by simpa using h'
    rfl

end Instances

section Functors

/-- Isomorphic functors to an acyclic category are equal. -/
theorem functor_eq_of_iso [IsAcyclicCat D] {F G : C ⥤ D} (e : F ≅ G) : F = G := by
  refine CategoryTheory.Functor.ext
    (fun x => IsAcyclicCat.obj_eq (e.hom.app x) (e.inv.app x)) fun x y f => ?_
  have h := e.hom.naturality f
  rw [eq_eqToHom (IsAcyclicCat.obj_eq (e.hom.app x) (e.inv.app x)) (e.hom.app x),
    eq_eqToHom (IsAcyclicCat.obj_eq (e.hom.app y) (e.inv.app y)) (e.hom.app y)] at h
  rw [← reassoc_of% h]
  simp

/-- An equivalence between acyclic categories is an isomorphism of categories. -/
theorem isIso_of_isEquivalence [IsAcyclicCat C] [IsAcyclicCat D] (F : C ⥤ D) [F.IsEquivalence] :
    F.IsIso :=
  (F.isEquivalence_iff_isIso_of_skeletal _ _ skeletal skeletal).1 inferInstance

/-- The two functors of an equivalence of acyclic categories are inverse to each other. -/
theorem functor_comp_inverse [IsAcyclicCat C] (e : C ≌ D) : e.functor ⋙ e.inverse = 𝟭 C :=
  functor_eq_of_iso e.unitIso.symm

/-- The two functors of an equivalence of acyclic categories are inverse to each other. -/
theorem inverse_comp_functor [IsAcyclicCat D] (e : C ≌ D) : e.inverse ⋙ e.functor = 𝟭 D :=
  functor_eq_of_iso e.counitIso

end Functors

section Objects

/-- The objects of an acyclic category `C` with the partial order `x ≤ y` if and only if there is an
arrow `x ⟶ y`. In the book this is the poset `R(C)`, with the opposite order. -/
@[ext]
structure Objects (C : Type u) where
  /-- An object of `C` as an element of the poset. -/
  of ::
  /-- The underlying object. -/
  obj : C

instance [IsAcyclicCat C] : PartialOrder (Objects C) where
  le x y := Nonempty (x.obj ⟶ y.obj)
  le_refl x := ⟨𝟙 _⟩
  le_trans _ _ _ := fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩
  le_antisymm _ _ := fun ⟨f⟩ ⟨g⟩ => Objects.ext (IsAcyclicCat.obj_eq f g)

theorem Objects.le_iff [IsAcyclicCat C] {x y : Objects C} :
    x ≤ y ↔ Nonempty (x.obj ⟶ y.obj) := Iff.rfl

theorem Objects.of_le_of [IsAcyclicCat C] {x y : C} :
    Objects.of x ≤ Objects.of y ↔ Nonempty (x ⟶ y) := Iff.rfl

/-- The strict order of the objects: there is an arrow `x ⟶ y`, and `x ≠ y`. -/
theorem Objects.of_lt_of [IsAcyclicCat C] {x y : C} :
    Objects.of x < Objects.of y ↔ Nonempty (x ⟶ y) ∧ x ≠ y := by
  rw [lt_iff_le_and_ne, Objects.of_le_of]
  simp [Objects.ext_iff]

/-- The order of the objects is the only partial order in which `x ≤ y` if and only if there is an
arrow `x ⟶ y`. -/
theorem existsUnique_partialOrder [IsAcyclicCat C] :
    ∃! o : PartialOrder C, ∀ x y : C, o.le x y ↔ Nonempty (x ⟶ y) := by
  refine ⟨PartialOrder.lift Objects.of fun x y h => congrArg Objects.obj h,
    fun _ _ => Iff.rfl, fun o ho => ?_⟩
  refine PartialOrder.ext fun x y => (ho x y).trans Iff.rfl

/-- The order of the objects is the least preorder in which `x ≤ y` whenever there is an arrow
`x ⟶ y`. -/
theorem Objects.le_of_of_le_of [IsAcyclicCat C] (o : Preorder C)
    (ho : ∀ x y : C, (x ⟶ y) → o.le x y) {x y : C} (h : Objects.of x ≤ Objects.of y) :
    o.le x y :=
  Objects.of_le_of.1 h |>.elim (ho x y)

/-- The functor of an acyclic category to the poset of its objects. -/
def toObjects (C : Type u) [Category.{v} C] [IsAcyclicCat C] : C ⥤ Objects C where
  obj := Objects.of
  map f := homOfLE ⟨f⟩

@[simp]
theorem toObjects_obj [IsAcyclicCat C] (x : C) : (toObjects C).obj x = Objects.of x := rfl

/-- A functor from an acyclic category to a poset factors uniquely through the poset of
the objects. -/
theorem existsUnique_toObjects_comp [IsAcyclicCat C] {P : Type*} [PartialOrder P] (F : C ⥤ P) :
    ∃! G : Objects C ⥤ P, toObjects C ⋙ G = F := by
  refine ⟨{ obj := fun x => F.obj x.obj, map := fun f => homOfLE ?_ }, ?_, fun G hG => ?_⟩
  · obtain ⟨g⟩ := leOfHom f
    exact leOfHom (F.map g)
  · exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
  · subst hG
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

/-- An acyclic category is a poset, that is, isomorphic to the poset of its objects, if and only if
there is at most one arrow between any two objects. -/
theorem isIso_toObjects_iff [IsAcyclicCat C] : (toObjects C).IsIso ↔ Quiver.IsThin C := by
  constructor
  · exact fun _ x y => ⟨fun f g => (toObjects C).map_injective (Subsingleton.elim _ _)⟩
  · intro h
    have : (toObjects C).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
    have : (toObjects C).Full := ⟨fun f => ⟨(leOfHom f).some, Subsingleton.elim _ _⟩⟩
    have : (toObjects C).EssSurj := ⟨fun x => ⟨x.obj, ⟨Iso.refl _⟩⟩⟩
    have : (toObjects C).IsEquivalence := { }
    exact isIso_of_isEquivalence _

/-- For a poset, the order of its objects as an acyclic category is the given order. -/
def objectsOrderIso (P : Type*) [PartialOrder P] : Objects P ≃o P where
  toFun := Objects.obj
  invFun := Objects.of
  map_rel_iff' := ⟨fun h => ⟨homOfLE h⟩, fun ⟨f⟩ => leOfHom f⟩

/-- Functors between posets are the order-preserving maps. -/
def functorEquivOrderHom (P Q : Type*) [PartialOrder P] [PartialOrder Q] : (P ⥤ Q) ≃ (P →o Q) where
  toFun F := ⟨F.obj, F.monotone⟩
  invFun f := f.monotone.functor

end Objects

section LinearExtension

/-- A linear order `r` on the objects of a category, with `r x y` read as `x ≤ y`, is a **linear
extension** if `x < y` for distinct objects `x`, `y` with an arrow `x ⟶ y`. In the book the
linear order is written in the opposite direction. -/
structure IsLinearExtension (C : Type u) [Category.{v} C] (r : C → C → Prop) : Prop where
  /-- The relation is a linear order. -/
  isLinearOrder : IsLinearOrder C r
  /-- Arrows go up. -/
  rel_of_hom ⦃x y : C⦄ (hxy : x ≠ y) (f : x ⟶ y) : r x y

/-- The linear extensions of an acyclic category are the linear extensions of the poset of its
objects. -/
theorem isLinearExtension_iff [IsAcyclicCat C] {r : C → C → Prop} :
    IsLinearExtension C r ↔
      IsLinearOrder C r ∧ ∀ x y : C, Objects.of x ≤ Objects.of y → r x y := by
  constructor
  · refine fun h => ⟨h.1, fun x y ⟨f⟩ => ?_⟩
    have := h.1
    by_cases hxy : x = y
    · subst hxy
      exact refl_of r x
    · exact h.2 hxy f
  · exact fun h => ⟨h.1, fun x y _ f => h.2 x y ⟨f⟩⟩

/-- Every acyclic category has a linear extension. -/
theorem exists_isLinearExtension (C : Type u) [Category.{v} C] [IsAcyclicCat C] :
    ∃ r : C → C → Prop, IsLinearExtension C r := by
  have : IsPartialOrder C fun x y => Objects.of x ≤ Objects.of y :=
    { refl := fun x => le_refl (Objects.of x)
      trans := fun x y z => le_trans (a := Objects.of x)
      antisymm := fun x y h h' => congrArg Objects.obj (le_antisymm h h') }
  obtain ⟨s, hs, h⟩ := extend_partialOrder fun x y : C => Objects.of x ≤ Objects.of y
  exact ⟨s, isLinearExtension_iff.2 ⟨hs, fun x y => h x y⟩⟩

/-- A category with a linear extension in which every endomorphism is an identity is acyclic. -/
theorem IsLinearExtension.isAcyclicCat {r : C → C → Prop} (h : IsLinearExtension C r)
    (h' : ∀ ⦃x : C⦄ (f : x ⟶ x), f = 𝟙 x) : IsAcyclicCat C where
  end_eq_id f := h' f
  obj_eq {x y} f g := by
    by_contra hxy
    have := h.1
    exact hxy (antisymm_of r (h.2 hxy f) (h.2 (Ne.symm hxy) g))

end LinearExtension

section Indecomposable

/-- An arrow is **indecomposable** if it is not an identity and not a composition of two arrows that
are not identities. -/
def Indecomposable {x y : C} (f : x ⟶ y) : Prop :=
  ¬ MorphismProperty.identities C f ∧ ∀ ⦃z : C⦄ (g : x ⟶ z) (h : z ⟶ y), g ≫ h = f →
    MorphismProperty.identities C g ∨ MorphismProperty.identities C h

/-- A category is **graded** by `r` if `r` increases by `1` along every indecomposable arrow. In the
book `r` decreases by `1`. -/
def IsGradedBy (C : Type u) [Category.{v} C] (r : C → ℤ) : Prop :=
  ∀ ⦃x y : C⦄ (f : x ⟶ y), Indecomposable f → r y = r x + 1

/-- In a poset, the indecomposable arrows are the covering relations. -/
theorem indecomposable_homOfLE_iff {P : Type*} [PartialOrder P] {x y : P} (h : x ≤ y) :
    Indecomposable (homOfLE h) ↔ x ⋖ y := by
  simp only [Indecomposable, identities_iff]
  constructor
  · refine fun hf => ⟨lt_of_le_of_ne h hf.1, fun z hz hz' => ?_⟩
    rcases hf.2 (homOfLE hz.le) (homOfLE hz'.le) (Subsingleton.elim _ _) with rfl | rfl
    · exact lt_irrefl _ hz
    · exact lt_irrefl _ hz'
  · refine fun hf => ⟨hf.lt.ne, fun z g k _ => ?_⟩
    exact (hf.eq_or_eq (leOfHom g) (leOfHom k)).imp Eq.symm id

end Indecomposable

section Products

open Limits

/-- An acyclic category with binary products is a poset: there is at most one arrow between two
objects. -/
theorem isThin_of_hasBinaryProducts [IsAcyclicCat C] [HasBinaryProducts C] : Quiver.IsThin C := by
  refine fun x y => ⟨fun m₁ m₂ => ?_⟩
  -- The first projection of `x ⨯ y` has a section, so it is an isomorphism with inverse `lift`.
  have key (m : x ⟶ y) : (prod.fst : x ⨯ y ⟶ x) ≫ m = prod.snd := by
    have h : (prod.fst : x ⨯ y ⟶ x) ≫ prod.lift (𝟙 x) m = 𝟙 _ := IsAcyclicCat.end_eq_id _
    have h' := congrArg (· ≫ (prod.snd : x ⨯ y ⟶ y)) h
    simpa using h'
  have h : prod.lift (𝟙 x) m₁ ≫ (prod.fst : x ⨯ y ⟶ x) = 𝟙 x := prod.lift_fst _ _
  calc m₁ = prod.lift (𝟙 x) m₁ ≫ prod.fst ≫ m₁ := by rw [reassoc_of% h]
    _ = prod.lift (𝟙 x) m₁ ≫ prod.fst ≫ m₂ := by rw [key, key]
    _ = m₂ := by rw [reassoc_of% h]

/-- An acyclic category with binary coproducts is a poset. -/
theorem isThin_of_hasBinaryCoproducts [IsAcyclicCat C] [HasBinaryCoproducts C] :
    Quiver.IsThin C := by
  refine fun x y => ⟨fun m₁ m₂ => ?_⟩
  have key (m : x ⟶ y) : m ≫ (coprod.inr : y ⟶ x ⨿ y) = coprod.inl := by
    have h : coprod.desc m (𝟙 y) ≫ (coprod.inr : y ⟶ x ⨿ y) = 𝟙 _ := IsAcyclicCat.end_eq_id _
    have h' := congrArg ((coprod.inl : x ⟶ x ⨿ y) ≫ ·) h
    simpa using h'
  have h : (coprod.inr : y ⟶ x ⨿ y) ≫ coprod.desc m₁ (𝟙 y) = 𝟙 y := coprod.inr_desc _ _
  calc m₁ = (m₁ ≫ coprod.inr) ≫ coprod.desc m₁ (𝟙 y) := by rw [Category.assoc, h, Category.comp_id]
    _ = (m₂ ≫ coprod.inr) ≫ coprod.desc m₁ (𝟙 y) := by rw [key, key]
    _ = m₂ := by rw [Category.assoc, h, Category.comp_id]

end Products

end AcyclicCat

end TopComb
