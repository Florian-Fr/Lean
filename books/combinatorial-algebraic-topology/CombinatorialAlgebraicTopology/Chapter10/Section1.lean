module

public import TopComb.AcyclicCat.Nerve

/-!
# Chapter 10, Section 1: Acyclic categories

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 10.1, pp. 151–153.

A category is acyclic, `IsAcyclicCat C`, if every endomorphism is an identity and arrows in both
directions between two objects exist only if the objects are equal. No finiteness is assumed, and
the objects and the arrows may lie in any universes.

**Direction.** The book writes `x ≥ y` if there is an arrow `x ⟶ y`. Here, as in Mathlib, `x ≤ y`
means that there is an arrow `x ⟶ y`; so the posets `P` of this chapter are the opposites of those
of the book, and `Objects C`, the poset of the objects of `C`, is the opposite of `R(C)`.
-/

@[expose] public section

open CategoryTheory TopComb TopComb.AcyclicCat

universe v u

namespace CombinatorialAlgebraicTopology

variable {C : Type u} [Category.{v} C]

/-- **Definition 10.1** (p. 151). A category is acyclic if and only if only identity morphisms have
inverses, and any morphism from an object to itself is an identity. -/
theorem definition_10_1 : IsAcyclicCat C ↔
    (∀ ⦃x y : C⦄ (f : x ⟶ y), IsIso f → MorphismProperty.identities C f) ∧
      ∀ ⦃x : C⦄ (f : x ⟶ x), f = 𝟙 x :=
  isAcyclicCat_iff_identities

/-- The text after **Definition 10.1** (p. 151): a poset, viewed as a category, is acyclic. -/
theorem definition_10_1_poset (P : Type*) [PartialOrder P] : IsAcyclicCat P := inferInstance

/-- The text after **Definition 10.1** (p. 152): a category is acyclic if and only if for distinct
objects `x`, `y` at most one of the sets of morphisms `x ⟶ y`, `y ⟶ x` is nonempty, and the
identity is the only morphism from an object to itself. -/
theorem definition_10_1_criterion : IsAcyclicCat C ↔
    (∀ x y : C, x ≠ y → ¬ (Nonempty (x ⟶ y) ∧ Nonempty (y ⟶ x))) ∧
      ∀ x : C, (Set.univ : Set (x ⟶ x)) = {𝟙 x} :=
  isAcyclicCat_iff_ne

/-- The text after **Definition 10.1** (p. 152), the poset `R(C)`: there is exactly one partial
order on the objects of an acyclic category in which `x ≤ y` if and only if there is a morphism
`x ⟶ y`. -/
theorem definition_10_1_order [IsAcyclicCat C] :
    ∃! o : PartialOrder C, ∀ x y : C, o.le x y ↔ Nonempty (x ⟶ y) :=
  existsUnique_partialOrder

/-- The text after **Definition 10.1** (p. 152): the order of `R(C)` is contained in every partial
order in which `x ≤ y` whenever there is a morphism `x ⟶ y`. -/
theorem definition_10_1_order_least [IsAcyclicCat C] (o : PartialOrder C)
    (ho : ∀ x y : C, (x ⟶ y) → o.le x y) {x y : C} (h : Objects.of x ≤ Objects.of y) :
    o.le x y :=
  Objects.le_of_of_le_of o.toPreorder ho h

/-- The text after **Definition 10.1** (p. 152): an acyclic category is a poset, that is, the
functor to the poset of its objects is an isomorphism, if and only if there is at most one morphism
between any two objects. -/
theorem definition_10_1_thin [IsAcyclicCat C] : (toObjects C).IsIso ↔ Quiver.IsThin C :=
  isIso_toObjects_iff

/-- The text before **Definition 10.2** (p. 152): a morphism is indecomposable if it is not an
identity and not a composition of two morphisms that are not identities. -/
theorem indecomposable_def {x y : C} (f : x ⟶ y) : Indecomposable f ↔
    ¬ MorphismProperty.identities C f ∧ ∀ ⦃z : C⦄ (g : x ⟶ z) (h : z ⟶ y), g ≫ h = f →
      MorphismProperty.identities C g ∨ MorphismProperty.identities C h := Iff.rfl

/-- The text before **Definition 10.2** (p. 152): the category is graded by `r` if `r` changes by
one along every indecomposable morphism. In the direction used here `r` increases; the function of
the book is `-r`. -/
theorem graded_def (r : C → ℤ) : IsGradedBy C r ↔
    ∀ ⦃x y : C⦄ (f : x ⟶ y), Indecomposable f → r y = r x + 1 := Iff.rfl

/-- **Definition 10.2** (p. 152). A linear order `r` on the objects of `C`, with `r x y` read as
`x ≤ y`, is a linear extension of `C` if `r x y` for any two distinct objects with a morphism
`x ⟶ y`. -/
theorem definition_10_2 (r : C → C → Prop) : IsLinearExtension C r ↔
    IsLinearOrder C r ∧ ∀ ⦃x y : C⦄, x ≠ y → Nonempty (x ⟶ y) → r x y :=
  ⟨fun h => ⟨h.1, fun _ _ hxy ⟨f⟩ => h.2 hxy f⟩, fun h => ⟨h.1, fun _ _ hxy f => h.2 hxy ⟨f⟩⟩⟩

/-- The text after **Definition 10.2** (p. 153): the linear extensions of `C` are the linear
extensions of the poset `R(C)`. -/
theorem definition_10_2_order [IsAcyclicCat C] {r : C → C → Prop} : IsLinearExtension C r ↔
    IsLinearOrder C r ∧ ∀ x y : C, Objects.of x ≤ Objects.of y → r x y :=
  isLinearExtension_iff

/-- The text after **Definition 10.2** (p. 153): an acyclic category has a linear extension. -/
theorem definition_10_2_exists (C : Type u) [Category.{v} C] [IsAcyclicCat C] :
    ∃ r : C → C → Prop, IsLinearExtension C r :=
  exists_isLinearExtension C

/-- The text after **Definition 10.2** (p. 153): if a category has a linear extension and every
morphism of an object to itself is an identity, then it is acyclic. -/
theorem definition_10_2_converse {r : C → C → Prop} (h : IsLinearExtension C r)
    (h' : ∀ ⦃x : C⦄ (f : x ⟶ x), f = 𝟙 x) : IsAcyclicCat C :=
  h.isAcyclicCat h'

/-- **Definition 10.3** (p. 153). A map `f : P → Q` between posets is order-preserving,
`Monotone f`, if and only if `x < y` implies `f x ≤ f y`. -/
theorem definition_10_3 {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P → Q) :
    Monotone f ↔ ∀ ⦃x y : P⦄, x < y → f x ≤ f y :=
  monotone_iff_forall_lt

/-- The text after **Definition 10.3** (p. 153): order-preserving maps between posets are the
functors between them. -/
theorem definition_10_3_functor (P Q : Type*) [PartialOrder P] [PartialOrder Q] :
    ∃ e : (P ⥤ Q) ≃ (P →o Q), ∀ F x, e F x = F.obj x :=
  ⟨functorEquivOrderHom P Q, fun _ _ => rfl⟩

/-- The text after **Definition 10.3** (p. 153): the category `AC` of acyclic categories is a full
subcategory of the category of small categories. -/
theorem definition_10_3_AC : (ObjectProperty.ι fun C : Cat.{v, u} => IsAcyclicCat C).Full ∧
    (ObjectProperty.ι fun C : Cat.{v, u} => IsAcyclicCat C).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- The text after **Definition 10.3** (p. 153): posets with all functors between them form a full
subcategory of `AC`. -/
theorem definition_10_3_posets : AC.ofPartOrd.{u}.Full ∧ AC.ofPartOrd.{u}.Faithful :=
  ⟨inferInstance, inferInstance⟩

end CombinatorialAlgebraicTopology
