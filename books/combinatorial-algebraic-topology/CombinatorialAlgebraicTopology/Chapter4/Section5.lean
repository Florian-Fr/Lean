module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Chapter 4, Section 5: Comma categories

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 4.5, pp. 74–75: Definitions 4.35 and 4.36.

The category `(x ↓ C)` of the objects below `x` is `Under x`, the category `(x ↑ C)` of the objects
above `x` is `Over x`, and the comma category `(F ↓ G)` is `Comma F G`.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CombinatorialAlgebraicTopology

/-- **Definition 4.35** (p. 74), the category `(x ↓ C)` of the objects below `x`: its objects are
the morphisms from `x`, and a morphism from `m₁ : x → y` to `m : x → z` is a morphism `m₂ : y → z`
with `m₂ ∘ m₁ = m`. The composition is the composition of the morphisms `m₂`. -/
theorem definition_4_35 {C : Type u₁} [Category.{v₁} C] (x : C) :
    (∀ {y : C} (m : x ⟶ y), ((Under.mk m).right = y ∧ (Under.mk m).hom = m)) ∧
    (∀ A : Under x, A = Under.mk A.hom) ∧
    (∀ {y z : C} (m₁ : x ⟶ y) (m : x ⟶ z), ∃ e : (Under.mk m₁ ⟶ Under.mk m) ≃
      {m₂ : y ⟶ z // m₁ ≫ m₂ = m}, ∀ f, (e f).1 = f.right) ∧
    ∀ {A B D : Under x} (f : A ⟶ B) (g : B ⟶ D), (f ≫ g).right = f.right ≫ g.right :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ => ⟨⟨fun f => ⟨f.right, Under.w f⟩,
    fun m => Under.homMk m.1 m.2, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩, fun _ _ => rfl⟩

/-- **The category of the objects above `x`** (p. 74): the objects of `(x ↑ C)` are the morphisms to
`x`, and a morphism from `m₁ : y → x` to `m : z → x` is a morphism `m₂ : y → z` with `m ∘ m₂ = m₁`.
-/
theorem definition_4_35_above {C : Type u₁} [Category.{v₁} C] (x : C) :
    (∀ {y : C} (m : y ⟶ x), ((Over.mk m).left = y ∧ (Over.mk m).hom = m)) ∧
    (∀ A : Over x, A = Over.mk A.hom) ∧
    (∀ {y z : C} (m₁ : y ⟶ x) (m : z ⟶ x), ∃ e : (Over.mk m₁ ⟶ Over.mk m) ≃
      {m₂ : y ⟶ z // m₂ ≫ m = m₁}, ∀ f, (e f).1 = f.left) ∧
    ∀ {A B D : Over x} (f : A ⟶ B) (g : B ⟶ D), (f ≫ g).left = f.left ≫ g.left :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ => ⟨⟨fun f => ⟨f.left, Over.w f⟩,
    fun m => Over.homMk m.1 m.2, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩, fun _ _ => rfl⟩

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {C : Type u₃}
  [Category.{v₃} C]

/-- **Definition 4.36** (p. 75) with (4.5): the objects of the comma category `(F ↓ G)` are the
triples `(x, y, m)` of an object `x` of `A`, an object `y` of `B` and a morphism `m` from `F(x)` to
`G(y)`. The morphisms from `(x₁, y₁, m₁)` to `(x₂, y₂, m₂)` are the pairs `(α, β)` of morphisms from
`x₁` to `x₂` and from `y₁` to `y₂` with `m₂ ∘ F(α) = G(β) ∘ m₁`, and they are composed
componentwise. -/
theorem definition_4_36 (F : A ⥤ C) (G : B ⥤ C) :
    (∃ e : Comma F G ≃ Σ (x : A) (y : B), (F.obj x ⟶ G.obj y),
      ∀ T, e T = ⟨T.left, T.right, T.hom⟩) ∧
    (∀ T₁ T₂ : Comma F G, ∃ e : (T₁ ⟶ T₂) ≃ {p : (T₁.left ⟶ T₂.left) × (T₁.right ⟶ T₂.right) //
      F.map p.1 ≫ T₂.hom = T₁.hom ≫ G.map p.2}, ∀ f, (e f).1 = (f.left, f.right)) ∧
    ∀ {T₁ T₂ T₃ : Comma F G} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃),
      (f ≫ g).left = f.left ≫ g.left ∧ (f ≫ g).right = f.right ≫ g.right :=
  ⟨⟨⟨fun T => ⟨T.left, T.right, T.hom⟩, fun T => ⟨T.1, T.2.1, T.2.2⟩, fun _ => rfl, fun _ => rfl⟩,
      fun _ => rfl⟩,
    fun _ _ => ⟨⟨fun f => ⟨(f.left, f.right), f.w⟩, fun p => ⟨p.1.1, p.1.2, p.2⟩, fun _ => rfl,
      fun _ => rfl⟩, fun _ => rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- **The special cases of the comma category** (p. 75): the category `(x ↓ C)` is the comma
category of the functor from the category with one morphism to `C` with the value `x` and of the
identity functor, `(x ↑ C)` is the comma category of these functors in the other order, and the
comma category of two identity functors is the category of the arrows of `C`. -/
theorem definition_4_36_special (x : C) :
    Under x = Comma (Functor.fromPUnit.{0} x) (𝟭 C) ∧
    Over x = Comma (𝟭 C) (Functor.fromPUnit.{0} x) ∧ Arrow C = Comma (𝟭 C) (𝟭 C) :=
  ⟨rfl, rfl, rfl⟩

end CombinatorialAlgebraicTopology
