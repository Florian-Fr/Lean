module

public import TopComb.AcyclicCat.Link

/-!
# Chapter 10, Section 3: Constructions

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 10.3, pp. 156–160.

The stack of `C` and `D` is Mathlib's join `C ⋆ D` of categories: there is exactly one morphism from
every object of `C` to every object of `D`. For posets it is the ordinal sum `P ⊕ₗ Q`.

**Direction.** Here `x ≤ y` means that there is a morphism `x ⟶ y`. So `C_{< x}`, `Below x`, is the
category of the morphisms `y ⟶ x` with `y ≠ x`, and `C_{> x}`, `Above x`, that of the morphisms
`x ⟶ y` with `y ≠ x`; in the notation of the book these are `C_{> x}` and `C_{< x}`. In this
convention the definition of the stack for acyclic categories and the one for posets agree.

The nondegenerate simplices of the nerve of `C`, ordered by passing to faces, form the poset
`Bd C`. For `s : Bd C`, `arrows s` is the set of all morphisms between vertices of `s`, and
`vertices s` the set of the vertices.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet TopComb TopComb.AcyclicCat
open scoped CategoryTheory.Join

universe v u v' u'

namespace CombinatorialAlgebraicTopology

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- **Section 10.3.1** (p. 156). The disjoint union of two acyclic categories is acyclic. -/
theorem section_10_3_1 [IsAcyclicCat C] [IsAcyclicCat D] : IsAcyclicCat (C ⊕ D) := inferInstance

/-- **Section 10.3.1** (p. 156). The disjoint union is the coproduct: functors on `C` and on `D`
with the same target define a unique functor on the disjoint union. -/
theorem section_10_3_1_coproduct {E : Type*} [Category* E] (F : C ⥤ E) (G : D ⥤ E) :
    ∃! H : C ⊕ D ⥤ E, Sum.inl_ C D ⋙ H = F ∧ Sum.inr_ C D ⋙ H = G :=
  existsUnique_sum_functor F G

/-- **Section 10.3.1** (p. 156). The nerve commutes with disjoint unions: every simplex of the nerve
of the disjoint union is the image of exactly one simplex of the nerve of `C` or of the nerve
of `D`. -/
theorem section_10_3_1_nerve (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] (n : ℕ) :
    Function.Bijective (β := (nerve (C ⊕ D)) _⦋n⦌) (Sum.elim
      (fun s : (nerve C) _⦋n⦌ => s ⋙ Sum.inl_ C D)
      fun s : (nerve D) _⦋n⦌ => s ⋙ Sum.inr_ C D) :=
  bijective_nerve_sum C D n

/-- **Definition 10.7** (p. 156), the objects. The objects of the stack are those of `C` and those
of `D`. -/
theorem definition_10_7_objects : ∃ e : C ⊕ D ≃ C ⋆ D,
    (∀ c, e (.inl c) = .left c) ∧ ∀ d, e (.inr d) = .right d :=
  ⟨{ toFun := fun x => match x with
      | .inl c => .left c
      | .inr d => .right d
     invFun := fun x => match x with
      | .left c => .inl c
      | .right d => .inr d
     left_inv := fun x => by cases x <;> rfl
     right_inv := fun x => by cases x <;> rfl }, fun _ => rfl, fun _ => rfl⟩

/-- **Definition 10.7** (pp. 156–157), the morphisms. The inclusions of `C` and of `D` in the stack
are full subcategories, there is a single morphism from an object of `C` to an object of `D`, and
there is no morphism from an object of `D` to an object of `C`. -/
theorem definition_10_7_morphisms :
    ((Join.inclLeft C D).Full ∧ (Join.inclLeft C D).Faithful) ∧
      ((Join.inclRight C D).Full ∧ (Join.inclRight C D).Faithful) ∧
      ∀ (c : C) (d : D), Nonempty (Unique ((.left c : C ⋆ D) ⟶ .right d)) ∧
        IsEmpty ((.right d : C ⋆ D) ⟶ .left c) :=
  ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩, fun c d =>
    ⟨⟨⟨⟨Join.edge c d⟩, fun _ => Subsingleton.elim _ _⟩⟩, ⟨Join.false_of_right_to_left⟩⟩⟩

/-- **Definition 10.7** (p. 156). The stack of two acyclic categories is acyclic; the converse holds
as well. -/
theorem definition_10_7 : IsAcyclicCat (C ⋆ D) ↔ IsAcyclicCat C ∧ IsAcyclicCat D :=
  isAcyclicCat_join_iff

/-- The text after **Definition 10.7** (p. 157): `C ⋆ 1` arises from `C` by adding a terminal
object, and `1 ⋆ C` by adding an initial object. -/
theorem definition_10_7_cones (C : Type u) [Category.{v} C] :
    Nonempty (IsTerminal (.right ⟨PUnit.unit⟩ : C ⋆ Discrete PUnit.{u' + 1})) ∧
      Nonempty (IsInitial (.left ⟨PUnit.unit⟩ : Discrete PUnit.{u' + 1} ⋆ C)) :=
  ⟨⟨isTerminalRight C⟩, ⟨isInitialLeft C⟩⟩

/-- **Definition 10.8** (p. 157), the order. In the stack `P ⊕ₗ Q` of two posets `x ≤ y` if and only
if `x ≤ y` in `P`, or `x ≤ y` in `Q`, or `x` is in `P` and `y` in `Q`. -/
theorem definition_10_8 {P Q : Type*} [PartialOrder P] [PartialOrder Q] :
    (∀ x y : P, Sum.inlₗ (β := Q) x ≤ Sum.inlₗ y ↔ x ≤ y) ∧
      (∀ x y : Q, Sum.inrₗ (α := P) x ≤ Sum.inrₗ y ↔ x ≤ y) ∧
      (∀ (x : P) (y : Q), Sum.inlₗ x ≤ Sum.inrₗ y) ∧
      ∀ (x : P) (y : Q), ¬ Sum.inrₗ y ≤ Sum.inlₗ x :=
  ⟨fun _ _ => Sum.Lex.inl_le_inl_iff, fun _ _ => Sum.Lex.inr_le_inr_iff,
    fun _ _ => Sum.Lex.inl_le_inr _ _, fun _ _ => Sum.Lex.not_inr_le_inl⟩

/-- **Definition 10.8** (p. 157). For posets the stack of acyclic categories is the stack of posets:
the functor that is the identity on `P` and on `Q` is an isomorphism of categories. -/
theorem definition_10_8_stack (P Q : Type*) [PartialOrder P] [PartialOrder Q] :
    ∃ F : P ⋆ Q ⥤ P ⊕ₗ Q, F.IsIso ∧ (∀ p, F.obj (.left p) = Sum.inlₗ p) ∧
      ∀ q, F.obj (.right q) = Sum.inrₗ q :=
  ⟨joinToSumLex P Q, inferInstance, fun _ => rfl, fun _ => rfl⟩

/-- **Section 10.3.3** (p. 158), deletions. For a set `S` of objects the nerve of `C ∖ S` is the
subcomplex of the nerve of `C` of all simplices without a vertex in `S`; the isomorphism is
induced by the inclusion of `C ∖ S` in `C`. -/
theorem section_10_3_3_deletion (S : Set C) :
    ∃ (K : (nerve C).Subcomplex) (e : nerve (Deletion C S) ≅ (K : SSet)),
      (∀ (n : ℕ) (s : (nerve C) _⦋n⦌), s ∈ K.obj (op ⦋n⦌) ↔ ∀ i : Fin (n + 1), s.obj i ∉ S) ∧
        e.hom ≫ K.ι = nerveMap (ObjectProperty.ι _) :=
  ⟨nerveDeletion C S, nerveDeletionIso C S, fun _ s => mem_nerveDeletion_iff s,
    nerveDeletionIso_hom_ι S⟩

/-- **Section 10.3.3** (p. 158). The categories of objects above and below an object `x` of an
acyclic category, with and without the identity of `x`, are acyclic. -/
theorem section_10_3_3_acyclic [IsAcyclicCat C] (x : C) : IsAcyclicCat (Over x) ∧
    IsAcyclicCat (Below x) ∧ IsAcyclicCat (Under x) ∧ IsAcyclicCat (Above x) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- **Section 10.3.3** (p. 158). `C_{< x}` is `C_{≤ x}` without the object `𝟙 x`, and `C_{> x}` is
`C_{≥ x}` without the object `𝟙 x`. -/
theorem section_10_3_3_ne [IsAcyclicCat C] {x : C} :
    (∀ f : Over x, f.left ≠ x ↔ f ≠ Over.mk (𝟙 x)) ∧
      ∀ f : Under x, f.right ≠ x ↔ f ≠ Under.mk (𝟙 x) :=
  ⟨over_ne_iff, under_ne_iff⟩

/-- **Section 10.3.3** (p. 158). For posets the four categories are the subposets of the elements
`≤ x`, `< x`, `≥ x`, `> x`. -/
theorem section_10_3_3_posets {P : Type*} [PartialOrder P] (x : P) :
    Nonempty (Over x ≌ Set.Iic x) ∧ Nonempty (Below x ≌ Set.Iio x) ∧
      Nonempty (Under x ≌ Set.Ici x) ∧ Nonempty (Above x ≌ Set.Ioi x) :=
  ⟨⟨overEquivIic x⟩, ⟨belowEquivIio x⟩, ⟨underEquivIci x⟩, ⟨aboveEquivIoi x⟩⟩

/-- **Display (10.2)** (p. 158), first equation, for the posets of simplices. The nondegenerate
simplices of the nerve of the stack `C_{< x} ⋆ C_{> x}` correspond to the nondegenerate
simplices of positive dimension of the nerve of `C` with the vertex `x`, which index the simplices
of the link of `x`. The bijection is an isomorphism for the face relation and lowers the dimension
by one, and the functor `C_{< x} ⋆ C_{> x} ⥤ C` sends a simplex of the link to the face opposite to
`x` of the corresponding simplex. -/
theorem display_10_2_simplices [IsAcyclicCat C] (x : C) :
    ∃ e : Bd (Below x ⋆ Above x) ≃o {s : Bd C // x ∈ vertices s ∧ s.dim ≠ 0}, ∀ t,
      (e t : Bd C).dim = t.dim + 1 ∧
        arrows (linkMap x t) = {a | a ∈ arrows (e t : Bd C) ∧ a.left ≠ x ∧ a.right ≠ x} :=
  ⟨linkOrderIso x, fun t => ⟨dim_linkOrderIso t, arrows_linkOrderIso t⟩⟩

/-- **Display (10.3)** (p. 158), for the posets of simplices. In the nerve of the stack
`C_{< x} ⋆ 1 ⋆ C_{> x}`, the nondegenerate simplices with the vertex `pt`, the object of `1`,
correspond to the nondegenerate simplices of the nerve of `C` with the vertex `x`. The
bijection is an isomorphism for the face relation, keeps the dimension and is induced by the functor
`C_{< x} ⋆ 1 ⋆ C_{> x} ⥤ C`. -/
theorem display_10_3_simplices [IsAcyclicCat C] (x : C) :
    ∃ e : {s : Bd (Below x ⋆ (Discrete PUnit.{v + 1} ⋆ Above x)) // StarCat.pt x ∈ vertices s} ≃o
      {t : Bd C // x ∈ vertices t}, ∀ s, (e s : Bd C).dim = s.1.dim ∧
        arrows (e s : Bd C) = (starFunctor x).mapArrow.obj '' arrows s.1 :=
  ⟨starOrderIso x, fun s => ⟨rfl, arrows_bdMap starFunctor_reflects s.1⟩⟩

/-- **Proposition 10.9** (p. 159). An acyclic category that has all products of two elements is a
poset. -/
theorem proposition_10_9 [IsAcyclicCat C] [HasBinaryProducts C] : (toObjects C).IsIso :=
  isIso_toObjects_iff.2 isThin_of_hasBinaryProducts

/-- The text after **Proposition 10.9** (p. 159): an acyclic category that has all coproducts of two
elements is a poset. -/
theorem proposition_10_9_coproducts [IsAcyclicCat C] [HasBinaryCoproducts C] :
    (toObjects C).IsIso :=
  isIso_toObjects_iff.2 isThin_of_hasBinaryCoproducts

/-- **Definition 10.10** (p. 160), the elements. The elements of the barycentric subdivision `Bd C`,
the poset of the nondegenerate simplices of the nerve, are the objects of `C`, as chains of length
`0`, and the composable chains of morphisms that are not identities. -/
theorem definition_10_10_elements (C : Type u) [Category.{v} C] :
    ∃ e : Bd C ≃ Σ k, Chain C k, ∀ s, (e s).1 = s.dim ∧ (e s).2.obj ≍ s.simplex.obj :=
  ⟨bdEquiv C, fun _ => ⟨rfl, HEq.rfl⟩⟩

/-- **Definition 10.10** (p. 160), the minimal elements. They are the objects of `C`. -/
theorem definition_10_10_minimal [IsAcyclicCat C] :
    Function.Injective (bdOfObj (C := C)) ∧ ∀ s : Bd C, IsMin s ↔ ∃ c : C, s = bdOfObj c :=
  ⟨bdOfObj_injective, fun _ => bd_isMin_iff⟩

/-- **Definition 10.10** (p. 160), the elementary relations. The covering relations of `Bd C` are
given by the faces of codimension one: composing two morphisms of the chain, or removing the first
or the last morphism; see `definition_10_4_face_inner` and the theorems after it. -/
theorem definition_10_10_covBy [IsAcyclicCat C] {s t : Bd C} : s ⋖ t ↔
    ∃ (n : ℕ) (σ : (nerve C) _⦋n + 1⦌) (hσ : σ ∈ (nerve C).nonDegenerate (n + 1))
      (i : Fin (n + 2)), t = N.mk σ hσ ∧ s = N.mk ((nerve C).δ i σ) (nonDegenerate_δ hσ i) :=
  N_covBy_iff

/-- **Definition 10.10** (p. 160), the order. It is generated by the elementary relations. -/
theorem definition_10_10_order [IsAcyclicCat C] {s t : Bd C} :
    s ≤ t ↔ Relation.ReflTransGen (· ⋖ ·) s t :=
  N_le_iff_reflTransGen

end CombinatorialAlgebraicTopology
