module

public import TopComb.AcyclicCat.Intervals

/-!
# Chapter 10, Section 5: The direct product

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 10.5, pp. 168–169.

The direct product of categories is Mathlib's category `C × D`. Here `x ≤ y` in a poset means that
there is a morphism `x ⟶ y`.
-/

@[expose] public section

open CategoryTheory TopComb TopComb.AcyclicCat

universe v u v' u'

namespace CombinatorialAlgebraicTopology

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- **Definition 10.20** (p. 169). The objects of the direct product `C × D` are the pairs of
objects; the morphisms from `(x₁, y₁)` to `(x₂, y₂)` are the pairs of morphisms `x₁ ⟶ x₂`,
`y₁ ⟶ y₂`, and the composition is formed in both factors. -/
theorem definition_10_20 (x y : C × D) :
    ∃ e : (x ⟶ y) ≃ (x.1 ⟶ y.1) × (x.2 ⟶ y.2), (∀ f, e f = (f.1, f.2)) ∧
      ∀ (z : C × D) (f : x ⟶ y) (g : y ⟶ z), (f ≫ g).1 = f.1 ≫ g.1 ∧ (f ≫ g).2 = f.2 ≫ g.2 :=
  ⟨{ toFun := fun f => (f.1, f.2)
     invFun := fun f => (f.1, f.2) }, fun _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- The text after **Definition 10.20** (p. 169): the direct product of acyclic categories is
acyclic. -/
theorem definition_10_20_acyclic [IsAcyclicCat C] [IsAcyclicCat D] : IsAcyclicCat (C × D) :=
  inferInstance

/-- The text after **Definition 10.20** (p. 169): for posets the direct product is the product of
the posets, with `(p₁, q₁) ≤ (p₂, q₂)` if and only if `p₁ ≤ p₂` and `q₁ ≤ q₂`. The functor
`toObjects` identifies the category `P × Q` with the poset of its objects, and this poset is the
product of the posets `P` and `Q`. -/
theorem definition_10_20_posets (P Q : Type*) [PartialOrder P] [PartialOrder Q] :
    (toObjects (P × Q)).IsIso ∧ (∀ a b : P × Q, a ≤ b ↔ a.1 ≤ b.1 ∧ a.2 ≤ b.2) ∧
      ∃ e : Objects (P × Q) ≃o P × Q, ∀ a, e (.of a) = a := by
  refine ⟨isIso_toObjects_iff.2 inferInstance, fun _ _ => Iff.rfl,
    { toFun := Objects.obj
      invFun := Objects.of
      map_rel_iff' := ?_ }, fun _ => rfl⟩
  exact ⟨fun h => ⟨(homOfLE h.1, homOfLE h.2)⟩, fun ⟨f⟩ => ⟨leOfHom f.1, leOfHom f.2⟩⟩

/-- The text after **Definition 10.20** (p. 169): the poset of the objects of a product of acyclic
categories is the product of the posets of the objects. -/
theorem definition_10_20_objects [IsAcyclicCat C] [IsAcyclicCat D] :
    ∃ e : Objects (C × D) ≃o Objects C × Objects D, ∀ x y, e (.of (x, y)) = (.of x, .of y) :=
  ⟨objectsProdOrderIso, fun _ _ => rfl⟩

end CombinatorialAlgebraicTopology
