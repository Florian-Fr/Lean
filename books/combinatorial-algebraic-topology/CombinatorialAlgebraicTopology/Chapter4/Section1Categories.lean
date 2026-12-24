module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Chapter 4, Section 1: Categories, isomorphisms and the first examples

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 4.1, pp. 59–62: Definition 4.1 and
Examples 4.2–4.10.

Categories are the categories of Mathlib. The composite `m₂ ∘ m₁` of the book is written `m₁ ≫ m₂`.
The category of a partially ordered set `P` of the book has a morphism from `x` to `y` if `x ≥ y`;
this is the category of the dual order `Pᵒᵈ` in Mathlib.
-/

@[expose] public section

open CategoryTheory

universe v u w

namespace CombinatorialAlgebraicTopology

section Categories

variable {C : Type u} [Category.{v} C]

/-- **Definition 4.1** (pp. 59–60): in a category the composition of morphisms is associative, and
every object `a` has exactly one morphism `1ₐ` from `a` to `a` with `f ≫ 1ₐ = f` and `1ₐ ≫ g = g`
for all morphisms `f` to `a` and `g` from `a`. Conversely, sets of morphisms with a composition of
these properties form a category. -/
theorem definition_4_1 :
    (∀ (C : Type u) [Category.{v} C],
      (∀ {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d), (f ≫ g) ≫ h = f ≫ g ≫ h) ∧
      ∀ a : C, ∃! e : a ⟶ a, (∀ (b : C) (f : b ⟶ a), f ≫ e = f) ∧
        ∀ (b : C) (g : a ⟶ b), e ≫ g = g) ∧
    ∀ (O : Type u) (M : O → O → Type v) (comp : ∀ {a b c : O}, M a b → M b c → M a c),
      (∀ {a b c d : O} (f : M a b) (g : M b c) (h : M c d),
        comp (comp f g) h = comp f (comp g h)) →
      (∀ a : O, ∃ e : M a a, (∀ (b : O) (f : M b a), comp f e = f) ∧
        ∀ (b : O) (g : M a b), comp e g = g) →
      ∃ (_ : Category.{v} O) (e : ∀ a b : O, (a ⟶ b) ≃ M a b), ∀ {a b c : O} (f : a ⟶ b)
        (g : b ⟶ c), e a c (f ≫ g) = comp (e a b f) (e b c g) := by
  refine ⟨fun C _ => ⟨fun f g h => Category.assoc f g h, fun a => ⟨𝟙 a,
    ⟨fun _ f => Category.comp_id f, fun _ g => Category.id_comp g⟩, fun e he => ?_⟩⟩, ?_⟩
  · exact (Category.comp_id e).symm.trans (he.2 a (𝟙 a))
  · intro O M comp hassoc hid
    choose e he using hid
    exact ⟨{ Hom := M
             id := e
             comp := comp
             id_comp := fun {_ _} g => (he _).2 _ g
             comp_id := fun {_ _} f => (he _).1 _ f
             assoc := hassoc }, fun _ _ => Equiv.refl _, fun _ _ => rfl⟩

/-- **The opposite category** (p. 60): the morphisms from `x` to `y` in the opposite category are
the morphisms from `y` to `x`, with the same composition. -/
theorem section_4_1_opposite (x y z : C) :
    ∃ e : ∀ a b : C, (Opposite.op a ⟶ Opposite.op b) ≃ (b ⟶ a),
      ∀ (f : Opposite.op x ⟶ Opposite.op y) (g : Opposite.op y ⟶ Opposite.op z),
        e x z (f ≫ g) = e y z g ≫ e x y f :=
  ⟨fun a b => opEquiv (.op a) (.op b), fun _ _ => rfl⟩

/-- **Full subcategories** (p. 60): a class of objects of a category gives a full subcategory, with
the same morphisms, the same identities and the same composition. -/
theorem section_4_1_full_subcategory (P : ObjectProperty C) :
    (∀ X : P.FullSubcategory, P (P.ι.obj X)) ∧ (∀ X : C, P X → ∃ Y, P.ι.obj Y = X) ∧
      (∀ X Y : P.FullSubcategory, Function.Bijective (P.ι.map : (X ⟶ Y) → _)) :=
  ⟨fun X => X.property, fun X hX => ⟨⟨X, hX⟩, rfl⟩,
    fun X Y => P.fullyFaithfulι.map_bijective X Y⟩

/-- **Isomorphisms** (p. 60): a morphism is an isomorphism if and only if it has an inverse, that is
a morphism in the other direction such that both composites are identities. The inverse of an
isomorphism and the composite of two isomorphisms are isomorphisms, and the inverse of the composite
is the composite of the inverses in the reverse order. To be isomorphic is an equivalence relation
on the objects. The automorphisms of an object form a group with respect to the composition. -/
theorem section_4_1_isomorphism :
    (∀ {a b : C} (m : a ⟶ b), IsIso m ↔ ∃ m' : b ⟶ a, m ≫ m' = 𝟙 a ∧ m' ≫ m = 𝟙 b) ∧
    (∀ {a b : C} (m : a ⟶ b) [IsIso m], IsIso (inv m)) ∧
    (∀ {a b c : C} (m : a ⟶ b) (n : b ⟶ c) [IsIso m] [IsIso n],
      IsIso (m ≫ n) ∧ inv (m ≫ n) = inv n ≫ inv m) ∧
    Equivalence (fun a b : C => Nonempty (a ≅ b)) ∧
    ∀ (a : C) (f g : Aut a), (f * g).asIso.hom = g.asIso.hom ≫ f.asIso.hom ∧
      (f⁻¹).asIso.hom = f.asIso.inv ∧ (1 : Aut a).asIso.hom = 𝟙 a :=
  ⟨fun _ => ⟨fun h => h.out, fun h => ⟨h⟩⟩, fun _ _ => inferInstance,
    fun _ _ _ _ => ⟨inferInstance, IsIso.inv_comp⟩,
    ⟨fun a => ⟨Iso.refl a⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩,
    fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

end Categories

/-! ### Examples -/

/-- **Example 4.2** (p. 60), the category of sets, **Sets**: the morphisms are the maps of sets, and
two sets are isomorphic if and only if they have the same cardinality. -/
theorem example_4_2 (A B : Type u) :
    (∃ e : (A ⟶ B) ≃ (A → B), ∀ f a, e f a = f a) ∧
      (Nonempty (A ≅ B) ↔ Cardinal.mk A = Cardinal.mk B) :=
  ⟨⟨TypeCat.homEquiv, fun _ _ => rfl⟩, ⟨fun ⟨e⟩ => Cardinal.mk_congr e.toEquiv, fun h =>
    (Cardinal.eq.1 h).map Equiv.toIso⟩⟩

/-- **Example 4.3** (p. 61), the category of topological spaces, **Top**: the morphisms are the
continuous maps, and two spaces are isomorphic if and only if they are homeomorphic. -/
theorem example_4_3 (A B : Type u) [TopologicalSpace A] [TopologicalSpace B] :
    (∃ e : (TopCat.of A ⟶ TopCat.of B) ≃ C(A, B), ∀ f a, e f a = f a) ∧
      (Nonempty (TopCat.of A ≅ TopCat.of B) ↔ Nonempty (A ≃ₜ B)) :=
  ⟨⟨TopCat.Hom.equivContinuousMap _ _, fun _ _ => rfl⟩, ⟨fun ⟨e⟩ => ⟨TopCat.homeoOfIso e⟩,
    fun ⟨e⟩ => ⟨TopCat.isoOfHomeo (X := .of A) (Y := .of B) e⟩⟩⟩

/-- **Example 4.4** (p. 61), the category of groups, **Grp**: the morphisms are the group
homomorphisms, and two groups are isomorphic in the category if and only if they are isomorphic as
groups. -/
theorem example_4_4 (G H : Type u) [Group G] [Group H] :
    (∃ e : (GrpCat.of G ⟶ GrpCat.of H) ≃ (G →* H), ∀ f a, e f a = f a) ∧
      (Nonempty (GrpCat.of G ≅ GrpCat.of H) ↔ Nonempty (G ≃* H)) :=
  ⟨⟨⟨fun f => f.hom, GrpCat.ofHom, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩,
    ⟨fun ⟨e⟩ => ⟨e.groupIsoToMulEquiv⟩, fun ⟨e⟩ => ⟨e.toGrpIso⟩⟩⟩

/-- **Example 4.5** (p. 61), the category of abelian groups, **Ab**: the morphisms are the group
homomorphisms, and two abelian groups are isomorphic in the category if and only if they are
isomorphic as groups. -/
theorem example_4_5 (G H : Type u) [AddCommGroup G] [AddCommGroup H] :
    (∃ e : (AddCommGrpCat.of G ⟶ AddCommGrpCat.of H) ≃ (G →+ H), ∀ f a, e f a = f a) ∧
      (Nonempty (AddCommGrpCat.of G ≅ AddCommGrpCat.of H) ↔ Nonempty (G ≃+ H)) :=
  ⟨⟨⟨fun f => f.hom, AddCommGrpCat.ofHom, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩,
    ⟨fun ⟨e⟩ => ⟨e.addCommGroupIsoToAddEquiv⟩, fun ⟨e⟩ => ⟨e.toAddCommGrpIso⟩⟩⟩

/-- **Example 4.6** (p. 61), the category of modules over a ring `R`, **R-Mod**: the morphisms are
the module homomorphisms, and two modules are isomorphic in the category if and only if they are
isomorphic as `R`-modules. -/
theorem example_4_6 (R : Type v) [Ring R] (A B : Type u) [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] :
    (∃ e : (ModuleCat.of R A ⟶ ModuleCat.of R B) ≃ (A →ₗ[R] B), ∀ f a, e f a = f a) ∧
      (Nonempty (ModuleCat.of R A ≅ ModuleCat.of R B) ↔ Nonempty (A ≃ₗ[R] B)) :=
  ⟨⟨ModuleCat.homEquiv, fun _ _ => rfl⟩,
    ⟨fun ⟨e⟩ => ⟨e.toLinearEquiv⟩, fun ⟨e⟩ => ⟨e.toModuleIso⟩⟩⟩

/-- **Example 4.7** (p. 61), the category of vector spaces over a field `k`, **Vectₖ**: the
morphisms are the linear transformations, and two vector spaces are isomorphic in the category if
and only if they are isomorphic as vector spaces. -/
theorem example_4_7 (k : Type v) [Field k] (V W : Type u) [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] :
    (∃ e : (ModuleCat.of k V ⟶ ModuleCat.of k W) ≃ (V →ₗ[k] W), ∀ f a, e f a = f a) ∧
      (Nonempty (ModuleCat.of k V ≅ ModuleCat.of k W) ↔ Nonempty (V ≃ₗ[k] W)) :=
  example_4_6 k V W

/-- **Example 4.8** (pp. 61–62), the free category generated by a directed graph `G`: the objects
are the vertices, the morphisms from `x` to `y` are the directed paths from `x` to `y`, the identity
is the empty path and the composition is the concatenation of paths. Two vertices are isomorphic if
and only if they are equal. -/
theorem example_4_8 (G : Type u) [Quiver.{v} G] (x y : G) :
    (((Paths.of G).obj x ⟶ (Paths.of G).obj y) = Quiver.Path x y) ∧
    (𝟙 ((Paths.of G).obj x) = (Quiver.Path.nil : Quiver.Path x x)) ∧
    (∀ (z : G) (p : Quiver.Path x y) (q : Quiver.Path y z),
      CategoryStruct.comp (obj := Paths G) p q = p.comp q) ∧
    (Nonempty ((Paths.of G).obj x ≅ (Paths.of G).obj y) ↔ x = y) := by
  refine ⟨rfl, rfl, fun _ _ _ => rfl, fun ⟨e⟩ => ?_, fun h => h ▸ ⟨Iso.refl _⟩⟩
  let p : Quiver.Path x y := e.hom
  let q : Quiver.Path y x := e.inv
  have h : p.comp q = Quiver.Path.nil := e.hom_inv_id
  have h' : p.length + q.length = 0 := by
    rw [← Quiver.Path.length_comp, h, Quiver.Path.length_nil]
  exact Quiver.Path.eq_of_length_zero p (by omega)

/-- **Example 4.9** (p. 62), the category defined by a partially ordered set `P`: there is a
morphism from `x` to `y` if and only if `x ≥ y`, and then it is unique. Two elements are isomorphic
if and only if they are equal. -/
theorem example_4_9 (P : Type u) [PartialOrder P] (x y : P) :
    (Nonempty (OrderDual.toDual x ⟶ OrderDual.toDual y) ↔ x ≥ y) ∧
    Subsingleton (OrderDual.toDual x ⟶ OrderDual.toDual y) ∧
    (Nonempty (OrderDual.toDual x ≅ OrderDual.toDual y) ↔ x = y) :=
  ⟨⟨fun ⟨f⟩ => leOfHom f, fun h => ⟨homOfLE h⟩⟩, inferInstance,
    ⟨fun ⟨e⟩ => le_antisymm (leOfHom e.inv) (leOfHom e.hom), fun h => h ▸ ⟨Iso.refl _⟩⟩⟩

/-- **Example 4.10** (p. 62), the category defined by a group `G`: there is one object, its
morphisms are the elements of `G`, and the composition is the multiplication of the group. -/
theorem example_4_10 (G : Type u) [Group G] :
    Nonempty (Unique (SingleObj G)) ∧
    ∃ e : G ≃ (SingleObj.star G ⟶ SingleObj.star G), e 1 = 𝟙 _ ∧ ∀ g h, e (h * g) = e g ≫ e h :=
  ⟨⟨inferInstanceAs (Unique (Quiver.SingleObj G))⟩, Equiv.refl _, rfl, fun _ _ => rfl⟩

end CombinatorialAlgebraicTopology
