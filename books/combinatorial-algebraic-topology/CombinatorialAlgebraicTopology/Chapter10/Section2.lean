module

public import TopComb.AcyclicCat.Examples

/-!
# Chapter 10, Section 2: The regular trisp of composable morphism chains

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 10.2, pp. 153–156.

The nerve `Δ(C)` is Mathlib's simplicial set `nerve C`. Its nondegenerate `k`-simplices are the
`k`-simplices of the trisp of the book: the chains of `k` composable morphisms that are not
identities, `Chain C k`. A trisp is regular if its simplices are attached without identifications on
the boundary; for a simplicial set this is the property `SSet.Nonsingular`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet TopComb TopComb.AcyclicCat
open scoped CategoryTheory.Join

universe v u

namespace CombinatorialAlgebraicTopology

variable {C : Type u} [Category.{v} C]

/-- **Definition 10.4** (p. 153), the simplices. The nondegenerate `k`-simplices of the nerve are
the chains of `k` composable morphisms that are not identities; the chain of a simplex has the same
objects and the same morphisms. -/
theorem definition_10_4_simplices (C : Type u) [Category.{v} C] (k : ℕ) :
    ∃ e : (nerve C).nonDegenerate k ≃ Chain C k, ∀ s, (e s).obj = s.1.obj ∧
      ∀ i : Fin k, (e s).map i ≍ s.1.map (homOfLE i.castSucc_le_succ) :=
  ⟨nonDegenerateEquivChain C k, fun _ => ⟨rfl, fun _ => HEq.rfl⟩⟩

/-- **Definition 10.4** (p. 153), the vertices. The vertices of the nerve are the objects. -/
theorem definition_10_4_vertices (C : Type u) [Category.{v} C] :
    ∃ e : (nerve C) _⦋0⦌ ≃ C, ∀ s, e s = s.obj 0 :=
  ⟨nerveEquiv, fun _ => rfl⟩

/-- **Definition 10.4** (p. 154), the objects of the faces. The face number `i` skips the object
number `i`. -/
theorem definition_10_4_face_obj {k : ℕ} (s : (nerve C) _⦋k + 1⦌) (i : Fin (k + 2))
    (j : Fin (k + 1)) : ((nerve C).δ i s).obj j = s.obj (i.succAbove j) := rfl

/-- **Definition 10.4** (p. 154), faces of type (1). In the face that skips an inner object
`a_{t+1}` the morphism that passes this object is the composition of the adjacent morphisms. -/
theorem definition_10_4_face_inner {k : ℕ} (s : (nerve C) _⦋k + 2⦌) (t : Fin (k + 1)) :
    ((nerve C).δ t.succ.castSucc s).map (homOfLE t.castSucc_le_succ) ≍
      s.map (homOfLE t.castSucc.castSucc_le_succ) ≫
        s.map (homOfLE (show t.castSucc.succ ≤ t.succ.succ from
          Fin.succ_le_succ_iff.2 t.castSucc_le_succ)) :=
  δ_succ_map_castSucc_succ s t

/-- **Definition 10.4** (p. 154), the face of type (2). It is the chain without the first object and
the first morphism. -/
theorem definition_10_4_face_first {k : ℕ} (s : (nerve C) _⦋k + 1⦌) (i j : Fin (k + 1))
    (h : i ≤ j) :
    ((nerve C).δ 0 s).map (homOfLE h) = s.map (homOfLE (Fin.succ_le_succ_iff.2 h)) :=
  δ_zero_map s i j h

/-- **Definition 10.4** (p. 154), the face of type (3). It is the chain without the last object and
the last morphism. -/
theorem definition_10_4_face_last {k : ℕ} (s : (nerve C) _⦋k + 1⦌) (i j : Fin (k + 1))
    (h : i ≤ j) : ((nerve C).δ (Fin.last (k + 1)) s).map (homOfLE h) ≍
      s.map (homOfLE (Fin.castSucc_le_castSucc_iff.2 h)) :=
  δ_last_map s i j h

/-- The text after **Definition 10.4** (p. 154): the nerve of an acyclic category is regular. The
converse holds as well: a category whose nerve is regular is acyclic. -/
theorem definition_10_4_regular : (nerve C).Nonsingular ↔ IsAcyclicCat C :=
  nonsingular_nerve_iff

/-- **Example 10.5** (p. 154), the first category of Figure 10.1. There is an acyclic category with
morphisms `α : x ⟶ y`, `β : y ⟶ z` and `γ : x ⟶ z`, `γ ≠ α ≫ β`; its nerve has two different edges
with the vertices `x`, `z`, so it is not a simplicial complex. -/
theorem example_10_5_first : ∃ (C : Type) (_ : SmallCategory C) (_ : IsAcyclicCat C) (x y z : C)
    (α : x ⟶ y) (β : y ⟶ z) (γ : x ⟶ z), γ ≠ α ≫ β ∧ ∃ s t : (nerve C) _⦋1⦌,
      s ∈ (nerve C).nonDegenerate 1 ∧ t ∈ (nerve C).nonDegenerate 1 ∧ s ≠ t ∧
        Set.range s.obj = {x, z} ∧ Set.range t.obj = {x, z} := by
  obtain ⟨α, β, γ, h⟩ := triangleLabelling_ne
  exact ⟨_, inferInstance, inferInstance, _, _, _, α, β, γ, h, exists_edges_of_ne h⟩

/-- **Example 10.5** (p. 154), the second category of Figure 10.1. It is the stack of the category
with two objects and two parallel morphisms and of the category with one object; its nerve has two
different edges with the same vertices. -/
theorem example_10_5_second :
    IsAcyclicCat (WalkingParallelPair ⋆ Discrete PUnit.{1}) ∧
      ∃ s t : (nerve (WalkingParallelPair ⋆ Discrete PUnit.{1})) _⦋1⦌,
        s ∈ (nerve _).nonDegenerate 1 ∧ t ∈ (nerve _).nonDegenerate 1 ∧ s ≠ t ∧
          Set.range s.obj = {.left .zero, .left .one} ∧
            Set.range t.obj = {.left .zero, .left .one} := by
  refine ⟨inferInstance, exists_edges_of_ne
    (f := (Join.inclLeft _ _).map WalkingParallelPairHom.left)
    (g := (Join.inclLeft _ _).map WalkingParallelPairHom.right) fun h => ?_⟩
  cases congrArg ULift.down h

/-- **Example 10.5** (p. 154), the third category of Figure 10.1. There is an acyclic category with
morphisms `α : x ⟶ y`, `β : y ⟶ r`, `γ : x ⟶ z`, `τ : z ⟶ r` and `α ≫ β ≠ γ ≫ τ`; its nerve has two
different edges with the vertices `x`, `r`. -/
theorem example_10_5_third : ∃ (C : Type) (_ : SmallCategory C) (_ : IsAcyclicCat C) (x y z r : C)
    (α : x ⟶ y) (β : y ⟶ r) (γ : x ⟶ z) (τ : z ⟶ r), y ≠ z ∧ α ≫ β ≠ γ ≫ τ ∧
      ∃ s t : (nerve C) _⦋1⦌, s ∈ (nerve C).nonDegenerate 1 ∧ t ∈ (nerve C).nonDegenerate 1 ∧
        s ≠ t ∧ Set.range s.obj = {x, r} ∧ Set.range t.obj = {x, r} := by
  obtain ⟨α, β, γ, τ, h⟩ := squareLabelling_ne
  exact ⟨_, inferInstance, inferInstance, _, _, _, _, α, β, γ, τ,
    fun h => absurd (congrArg Labelling.Obj.elem h) (by decide), h, exists_edges_of_ne h⟩

/-- The text after **Example 10.5** (pp. 154–155): for a poset the simplices of the nerve are
determined by their sets of vertices, as in a simplicial complex. Among the acyclic categories this
characterizes the posets. -/
theorem example_10_5_posets [IsAcyclicCat C] : Quiver.IsThin C ↔
    ∀ (n : ℕ) (s t : (nerve C) _⦋n⦌), s ∈ (nerve C).nonDegenerate n →
      t ∈ (nerve C).nonDegenerate n → Set.range s.obj = Set.range t.obj → s = t :=
  isThin_iff_range_injective

/-- The text after **Example 10.5** (p. 154): for a poset `P` the simplices of the nerve, ordered by
passing to faces, are the nonempty finite chains of `P`, the simplices of the order complex. -/
theorem example_10_5_orderComplex (P : Type*) [PartialOrder P] :
    ∃ e : (nerve P).N ≃o {s : Set P // s.Nonempty ∧ s.Finite ∧ IsChain (· ≤ ·) s},
      ∀ x, (e x : Set P) = Set.range x.simplex.obj :=
  ⟨nerveNOrderIsoChains P, fun _ => rfl⟩

/-- **Proposition 10.6** (p. 155). The nerve is a functor from the category `AC` of acyclic
categories to the category of regular trisps, here the full subcategory of the nonsingular
simplicial sets. It sends `F` to the map that applies `F` to the chains. -/
theorem proposition_10_6 : ∃ Δ : AC.{v, u} ⥤
    ObjectProperty.FullSubcategory fun X : SSet.{max u v} => X.Nonsingular,
      ∃ h : ∀ X : AC.{v, u}, (Δ.obj X).obj = nerve X.obj, ∀ (X Y : AC.{v, u}) (F : X ⟶ Y),
        (Δ.map F).hom = eqToHom (h X) ≫ nerveMap F.hom.toFunctor ≫ eqToHom (h Y).symm :=
  ⟨AC.nerveFunctor, fun _ => rfl, fun _ _ _ => rfl⟩

/-- **Proposition 10.6** (p. 155), the image of a chain. The map of nerves sends the chain
`a₀ ⟶ ⋯ ⟶ aₖ` to the chain `F a₀ ⟶ ⋯ ⟶ F aₖ`. -/
theorem proposition_10_6_apply {D : Type u} [Category.{v} D] (F : C ⥤ D) {k : ℕ}
    (s : (nerve C) _⦋k⦌) (i : Fin (k + 1)) :
    ((nerveMap F).app (op ⦋k⦌) s).obj i = F.obj (s.obj i) := rfl

end CombinatorialAlgebraicTopology
