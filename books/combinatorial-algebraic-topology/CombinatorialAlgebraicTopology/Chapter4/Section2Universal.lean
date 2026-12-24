module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.GroupTheory.Coprod.Basic
public import TopComb.Graph.LoopGraphCat
public import TopComb.Hom.Coproduct
public import TopComb.Simplicial.CategoricalCoproduct

/-!
# Chapter 4, Section 2: Initial and terminal objects, products and coproducts

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 4.2, pp. 63–68: Definitions 4.16, 4.18,
4.20 and 4.22, Propositions 4.17 and 4.27 and Examples 4.19 and 4.21.

The category of a partially ordered set `P` of the book has a morphism from `x` to `y` if `x ≥ y`;
this is the category of the dual order `Pᵒᵈ` in Mathlib. The composite `m₂ ∘ m₁` is written
`m₁ ≫ m₂`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopComb

universe v u

namespace CombinatorialAlgebraicTopology

section Universal

variable {C : Type u} [Category.{v} C]

/-- **Definition 4.16** (p. 63): an object is an initial object if and only if there is exactly one
morphism from it to every object, and it is a terminal object if and only if there is exactly one
morphism to it from every object. -/
theorem definition_4_16 (X : C) :
    (Nonempty (IsInitial X) ↔ ∀ a, ∃! _ : X ⟶ a, True) ∧
      (Nonempty (IsTerminal X) ↔ ∀ a, ∃! _ : a ⟶ X, True) := by
  constructor
  · refine ⟨fun ⟨h⟩ a => ⟨h.to a, trivial, fun f _ => h.hom_ext f _⟩, fun h => ?_⟩
    choose f _ hf using h
    exact ⟨IsInitial.ofUniqueHom f fun a g => hf a g trivial⟩
  · refine ⟨fun ⟨h⟩ a => ⟨h.from a, trivial, fun f _ => h.hom_ext f _⟩, fun h => ?_⟩
    choose f _ hf using h
    exact ⟨IsTerminal.ofUniqueHom f fun a g => hf a g trivial⟩

/-- **Proposition 4.17** (p. 64): any two initial objects are isomorphic, and any two terminal
objects are isomorphic. -/
theorem proposition_4_17 {X Y : C} :
    (IsInitial X → IsInitial Y → Nonempty (X ≅ Y)) ∧
      (IsTerminal X → IsTerminal Y → Nonempty (X ≅ Y)) :=
  ⟨fun h h' => ⟨h.uniqueUpToIso h'⟩, fun h h' => ⟨h.uniqueUpToIso h'⟩⟩

/-- **Definition 4.18** (p. 64): an object `c` with morphisms `α : a → c` and `β : b → c` is a
coproduct of `a` and `b` if and only if for all morphisms `α' : a → d` and `β' : b → d` there is
exactly one morphism `γ : c → d` with `γ ∘ α = α'` and `γ ∘ β = β'`. -/
theorem definition_4_18 {a b c : C} (α : a ⟶ c) (β : b ⟶ c) :
    Nonempty (IsColimit (BinaryCofan.mk α β)) ↔
      ∀ (d : C) (α' : a ⟶ d) (β' : b ⟶ d), ∃! γ : c ⟶ d, α ≫ γ = α' ∧ β ≫ γ = β' := by
  constructor
  · rintro ⟨h⟩ d α' β'
    refine ⟨h.desc (BinaryCofan.mk α' β'), ⟨h.fac (BinaryCofan.mk α' β') ⟨WalkingPair.left⟩,
      h.fac (BinaryCofan.mk α' β') ⟨WalkingPair.right⟩⟩, fun γ hγ => ?_⟩
    exact BinaryCofan.IsColimit.hom_ext h
      (hγ.1.trans (h.fac (BinaryCofan.mk α' β') ⟨WalkingPair.left⟩).symm)
      (hγ.2.trans (h.fac (BinaryCofan.mk α' β') ⟨WalkingPair.right⟩).symm)
  · intro h
    choose γ hγ hu using h
    exact ⟨BinaryCofan.isColimitMk (fun s => γ _ s.inl s.inr) (fun s => (hγ _ _ _).1)
      (fun s => (hγ _ _ _).2) fun s m h₁ h₂ => hu _ _ _ m ⟨h₁, h₂⟩⟩

/-- **Definition 4.20** (p. 65): an object `c` with morphisms `α : c → a` and `β : c → b` is a
product of `a` and `b` if and only if for all morphisms `α' : d → a` and `β' : d → b` there is
exactly one morphism `γ : d → c` with `α ∘ γ = α'` and `β ∘ γ = β'`. -/
theorem definition_4_20 {a b c : C} (α : c ⟶ a) (β : c ⟶ b) :
    Nonempty (IsLimit (BinaryFan.mk α β)) ↔
      ∀ (d : C) (α' : d ⟶ a) (β' : d ⟶ b), ∃! γ : d ⟶ c, γ ≫ α = α' ∧ γ ≫ β = β' := by
  constructor
  · rintro ⟨h⟩ d α' β'
    refine ⟨h.lift (BinaryFan.mk α' β'), ⟨h.fac (BinaryFan.mk α' β') ⟨WalkingPair.left⟩,
      h.fac (BinaryFan.mk α' β') ⟨WalkingPair.right⟩⟩, fun γ hγ => ?_⟩
    exact BinaryFan.IsLimit.hom_ext h
      (hγ.1.trans (h.fac (BinaryFan.mk α' β') ⟨WalkingPair.left⟩).symm)
      (hγ.2.trans (h.fac (BinaryFan.mk α' β') ⟨WalkingPair.right⟩).symm)
  · intro h
    choose γ hγ hu using h
    exact ⟨BinaryFan.isLimitMk (fun s => γ _ s.fst s.snd) (fun s => (hγ _ _ _).1)
      (fun s => (hγ _ _ _).2) fun s m h₁ h₂ => hu _ _ _ m ⟨h₁, h₂⟩⟩

/-- **Proposition 4.27** (p. 67): any two coproducts of `a` and `b` are isomorphic, and any two
products of `a` and `b` are isomorphic. The isomorphisms are compatible with the structure
morphisms. -/
theorem proposition_4_27 {a b c₁ c₂ : C} :
    (∀ (α₁ : a ⟶ c₁) (β₁ : b ⟶ c₁) (α₂ : a ⟶ c₂) (β₂ : b ⟶ c₂),
      IsColimit (BinaryCofan.mk α₁ β₁) → IsColimit (BinaryCofan.mk α₂ β₂) →
        ∃ e : c₁ ≅ c₂, α₁ ≫ e.hom = α₂ ∧ β₁ ≫ e.hom = β₂) ∧
    ∀ (α₁ : c₁ ⟶ a) (β₁ : c₁ ⟶ b) (α₂ : c₂ ⟶ a) (β₂ : c₂ ⟶ b),
      IsLimit (BinaryFan.mk α₁ β₁) → IsLimit (BinaryFan.mk α₂ β₂) →
        ∃ e : c₁ ≅ c₂, e.hom ≫ α₂ = α₁ ∧ e.hom ≫ β₂ = β₁ :=
  ⟨fun _ _ _ _ h₁ h₂ => ⟨h₁.coconePointUniqueUpToIso h₂,
      h₁.comp_coconePointUniqueUpToIso_hom h₂ ⟨WalkingPair.left⟩,
      h₁.comp_coconePointUniqueUpToIso_hom h₂ ⟨WalkingPair.right⟩⟩,
    fun _ _ _ _ h₁ h₂ => ⟨h₁.conePointUniqueUpToIso h₂,
      h₁.conePointUniqueUpToIso_hom_comp h₂ ⟨WalkingPair.left⟩,
      h₁.conePointUniqueUpToIso_hom_comp h₂ ⟨WalkingPair.right⟩⟩⟩

end Universal

/-! ### Examples of initial and terminal objects -/

private theorem subsingleton_of_id_eq_one {G : GrpCat.{u}} (h : 𝟙 G = GrpCat.ofHom 1) :
    Subsingleton G := by
  have h1 : ∀ x : G, x = 1 := fun x => congrArg (fun f => f.hom x) h
  exact ⟨fun x y => (h1 x).trans (h1 y).symm⟩

/-- **The examples of initial objects** after Definition 4.16 (pp. 63–64): the empty set in
**Sets**, the group with one element in **Grp**, the graph without vertices in **Graphs**, the
complex without vertices in **ASC**, and, in the category of a partially ordered set, the largest
element. In **Sets**, **Grp** and the category of a partially ordered set there are no others. -/
theorem definition_4_16_initial :
    (∀ A : Type u, Nonempty (IsInitial A) ↔ IsEmpty A) ∧
    (∀ G : GrpCat.{u}, Nonempty (IsInitial G) ↔ Subsingleton G) ∧
    Nonempty (IsInitial LoopGraphCat.emptyObj.{u}) ∧
    Nonempty (IsInitial SimplicialComplexCat.emptyObj.{u}) ∧
    ∀ (P : Type u) [PartialOrder P] (x : P),
      Nonempty (IsInitial (OrderDual.toDual x)) ↔ ∀ y, y ≤ x := by
  refine ⟨Types.initial_iff_empty, fun G => ⟨?_, ?_⟩, ⟨LoopGraphCat.isInitialEmpty⟩,
    ⟨SimplicialComplexCat.isInitialEmpty⟩, fun P _ x => ⟨fun ⟨h⟩ y => ?_, fun h => ?_⟩⟩
  · rintro ⟨h⟩
    exact subsingleton_of_id_eq_one (h.hom_ext _ _)
  · intro h
    refine ⟨IsInitial.ofUniqueHom (fun H => GrpCat.ofHom 1) fun H m => ?_⟩
    refine GrpCat.hom_ext (MonoidHom.ext fun x => ?_)
    rw [Subsingleton.elim x 1, map_one, map_one]
  · exact leOfHom (h.to (OrderDual.toDual y))
  · exact ⟨IsInitial.ofUniqueHom (fun y => homOfLE (h (OrderDual.ofDual y)))
      fun _ _ => Subsingleton.elim _ _⟩

/-- **The examples of terminal objects** after Definition 4.16 (p. 64): the sets with one element in
**Sets**, the group with one element in **Grp**, the graph with one vertex and one loop in
**Graphs**, the complex with one vertex in **ASC**, and, in the category of a partially ordered set,
the least element. In **Sets**, **Grp** and the category of a partially ordered set there are no
others. -/
theorem definition_4_16_terminal :
    (∀ A : Type u, Nonempty (IsTerminal A) ↔ ∃! _ : A, True) ∧
    (∀ G : GrpCat.{u}, Nonempty (IsTerminal G) ↔ Subsingleton G) ∧
    Nonempty (IsTerminal LoopGraphCat.loopObj.{u}) ∧
    Nonempty (IsTerminal SimplicialComplexCat.pointObj.{u}) ∧
    ∀ (P : Type u) [PartialOrder P] (x : P),
      Nonempty (IsTerminal (OrderDual.toDual x)) ↔ ∀ y, x ≤ y := by
  refine ⟨fun A => ⟨fun ⟨h⟩ => ?_, fun ⟨a, _, ha⟩ => ?_⟩, fun G => ⟨?_, ?_⟩,
    ⟨LoopGraphCat.isTerminalLoop⟩,
    ⟨SimplicialComplexCat.isTerminalPoint⟩, fun P _ x => ⟨fun ⟨h⟩ y => ?_, fun h => ?_⟩⟩
  · have := Types.isTerminalEquivUnique A h
    exact ⟨default, trivial, fun b _ => Subsingleton.elim _ _⟩
  · exact ⟨(Types.isTerminalEquivUnique A).symm ⟨⟨a⟩, fun b => ha b trivial⟩⟩
  · rintro ⟨h⟩
    exact subsingleton_of_id_eq_one (h.hom_ext _ _)
  · intro h
    exact ⟨IsTerminal.ofUniqueHom (fun H => GrpCat.ofHom 1) fun H m =>
      GrpCat.hom_ext (MonoidHom.ext fun x => Subsingleton.elim _ _)⟩
  · exact leOfHom (h.from (OrderDual.toDual y))
  · exact ⟨IsTerminal.ofUniqueHom (fun y => homOfLE (h (OrderDual.ofDual y)))
      fun _ _ => Subsingleton.elim _ _⟩

/-! ### Examples of coproducts and products -/

/-- **Example 4.19** (p. 65): in **Sets**, **Graphs** and **ASC** the coproduct of two objects is
their disjoint union, and in **Grp** it is the free product of the groups; the structure morphisms
are the inclusions. -/
theorem example_4_19 :
    (∀ A B : Type u, Nonempty (IsColimit (BinaryCofan.mk (P := A ⊕ B)
      (TypeCat.ofHom Sum.inl) (TypeCat.ofHom Sum.inr)))) ∧
    (∀ (G H : Type u) [Group G] [Group H], Nonempty (IsColimit (BinaryCofan.mk
      (GrpCat.ofHom (Monoid.Coprod.inl : G →* Monoid.Coprod G H))
      (GrpCat.ofHom (Monoid.Coprod.inr : H →* Monoid.Coprod G H))))) ∧
    (∀ (V W : Type u) (G : LoopGraph V) (H : LoopGraph W), Nonempty (IsColimit (BinaryCofan.mk
      (LoopGraphCat.ofHom (H := G.sum H) (sumInl G.Adj H.Adj))
      (LoopGraphCat.ofHom (H := G.sum H) (sumInr G.Adj H.Adj))))) ∧
    ∀ X Y : SimplicialComplexCat.{u}, Nonempty (IsColimit (SimplicialComplexCat.sumCofan X Y)) := by
  refine ⟨fun A B => (definition_4_18 _ _).2 fun D f g => ?_,
    fun G H _ _ => (definition_4_18 _ _).2 fun D f g => ?_,
    fun V W G H => (definition_4_18 _ _).2 fun D f g => ?_,
    fun X Y => ⟨SimplicialComplexCat.isColimitSum X Y⟩⟩
  · refine ⟨TypeCat.ofHom (Sum.elim f g), ⟨rfl, rfl⟩, ?_⟩
    rintro m ⟨rfl, rfl⟩
    ext (a | b) <;> rfl
  · refine ⟨GrpCat.ofHom (Monoid.Coprod.lift f.hom g.hom), ⟨?_, ?_⟩, ?_⟩
    · exact GrpCat.hom_ext (Monoid.Coprod.lift_comp_inl _ _)
    · exact GrpCat.hom_ext (Monoid.Coprod.lift_comp_inr _ _)
    · rintro m ⟨rfl, rfl⟩
      exact GrpCat.hom_ext (Monoid.Coprod.hom_ext (Monoid.Coprod.lift_comp_inl _ _).symm
        (Monoid.Coprod.lift_comp_inr _ _).symm)
  · refine ⟨⟨Sum.elim (LoopGraphCat.hom f) (LoopGraphCat.hom g), ?_⟩, ⟨rfl, rfl⟩, ?_⟩
    · rintro a b (h | h)
      · exact (LoopGraphCat.hom f).map_rel h
      · exact (LoopGraphCat.hom g).map_rel h
    · rintro m ⟨rfl, rfl⟩
      refine LoopGraphCat.hom_ext fun v => ?_
      cases v <;> rfl

/-- **Example 4.21** (p. 66): in **Sets** the product of two sets is their direct product, and in
**Grp** the product of two groups is their direct product with the multiplication
`(g₁, h₁) (g₂, h₂) = (g₁ g₂, h₁ h₂)`; the structure morphisms are the projections. -/
theorem example_4_21 :
    (∀ A B : Type u, Nonempty (IsLimit (BinaryFan.mk (P := A × B)
      (TypeCat.ofHom Prod.fst) (TypeCat.ofHom Prod.snd)))) ∧
    ∀ (G H : Type u) [Group G] [Group H],
      (∀ (g₁ g₂ : G) (h₁ h₂ : H), (g₁, h₁) * (g₂, h₂) = (g₁ * g₂, h₁ * h₂)) ∧
      Nonempty (IsLimit (BinaryFan.mk (GrpCat.ofHom (MonoidHom.fst G H))
        (GrpCat.ofHom (MonoidHom.snd G H)))) := by
  refine ⟨fun A B => (definition_4_20 _ _).2 fun D f g => ?_,
    fun G H _ _ => ⟨fun _ _ _ _ => rfl, (definition_4_20 _ _).2 fun D f g => ?_⟩⟩
  · refine ⟨TypeCat.ofHom fun d => (f d, g d), ⟨rfl, rfl⟩, ?_⟩
    rintro m ⟨rfl, rfl⟩
    rfl
  · refine ⟨GrpCat.ofHom (f.hom.prod g.hom), ⟨rfl, rfl⟩, ?_⟩
    rintro m ⟨rfl, rfl⟩
    rfl

/-- **Definition 4.22** (p. 66): a partially ordered set is a lattice if and only if its category
has products and coproducts of any two objects. The product of two elements is their join and the
coproduct is their meet. -/
theorem definition_4_22 (P : Type u) [PartialOrder P] :
    ((∃ L : Lattice P, L.toPartialOrder = ‹PartialOrder P›) ↔
      (∀ a b : Pᵒᵈ, HasBinaryProduct a b) ∧ ∀ a b : Pᵒᵈ, HasBinaryCoproduct a b) ∧
    (∀ {a b c : P} (α : OrderDual.toDual c ⟶ OrderDual.toDual a)
      (β : OrderDual.toDual c ⟶ OrderDual.toDual b),
      Nonempty (IsLimit (BinaryFan.mk α β)) ↔ IsLUB {a, b} c) ∧
    ∀ {a b c : P} (α : OrderDual.toDual a ⟶ OrderDual.toDual c)
      (β : OrderDual.toDual b ⟶ OrderDual.toDual c),
      Nonempty (IsColimit (BinaryCofan.mk α β)) ↔ IsGLB {a, b} c := by
  have h₁ : ∀ {a b c : P} (α : OrderDual.toDual c ⟶ OrderDual.toDual a)
      (β : OrderDual.toDual c ⟶ OrderDual.toDual b),
      Nonempty (IsLimit (BinaryFan.mk α β)) ↔ IsLUB {a, b} c := by
    intro a b c α β
    rw [definition_4_20]
    constructor
    · intro h
      refine ⟨by rintro x (rfl | rfl); exacts [leOfHom α, leOfHom β], fun d hd => ?_⟩
      obtain ⟨γ, -, -⟩ := h (OrderDual.toDual d) (homOfLE (hd (Or.inl rfl)))
        (homOfLE (hd (Or.inr rfl)))
      exact leOfHom γ
    · intro h d α' β'
      refine ⟨homOfLE (h.2 (?_ : OrderDual.ofDual d ∈ upperBounds {a, b})),
        ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩
      rintro x (rfl | rfl)
      exacts [leOfHom α', leOfHom β']
  have h₂ : ∀ {a b c : P} (α : OrderDual.toDual a ⟶ OrderDual.toDual c)
      (β : OrderDual.toDual b ⟶ OrderDual.toDual c),
      Nonempty (IsColimit (BinaryCofan.mk α β)) ↔ IsGLB {a, b} c := by
    intro a b c α β
    rw [definition_4_18]
    constructor
    · intro h
      refine ⟨by rintro x (rfl | rfl); exacts [leOfHom α, leOfHom β], fun d hd => ?_⟩
      obtain ⟨γ, -, -⟩ := h (OrderDual.toDual d) (homOfLE (hd (Or.inl rfl)))
        (homOfLE (hd (Or.inr rfl)))
      exact leOfHom γ
    · intro h d α' β'
      refine ⟨homOfLE (h.2 (?_ : OrderDual.ofDual d ∈ lowerBounds {a, b})),
        ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩
      rintro x (rfl | rfl)
      exacts [leOfHom α', leOfHom β']
  refine ⟨⟨?_, ?_⟩, h₁, h₂⟩
  · rintro ⟨L, rfl⟩
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · obtain ⟨h⟩ := (h₁ (homOfLE (le_sup_left : a.ofDual ≤ a.ofDual ⊔ b.ofDual))
        (homOfLE (le_sup_right : b.ofDual ≤ a.ofDual ⊔ b.ofDual))).2 isLUB_pair
      exact ⟨⟨⟨_, h⟩⟩⟩
    · obtain ⟨h⟩ := (h₂ (homOfLE (inf_le_left : a.ofDual ⊓ b.ofDual ≤ a.ofDual))
        (homOfLE (inf_le_right : a.ofDual ⊓ b.ofDual ≤ b.ofDual))).2 isGLB_pair
      exact ⟨⟨⟨_, h⟩⟩⟩
  · rintro ⟨hp, hc⟩
    have hs : ∀ a b : P, ∃ c, IsLUB {a, b} c := fun a b =>
      have := hp (OrderDual.toDual a) (OrderDual.toDual b)
      ⟨_, (h₁ (prod.fst : (OrderDual.toDual a) ⨯ (OrderDual.toDual b) ⟶ _) prod.snd).1
        ⟨prodIsProd _ _⟩⟩
    have hi : ∀ a b : P, ∃ c, IsGLB {a, b} c := fun a b =>
      have := hc (OrderDual.toDual a) (OrderDual.toDual b)
      ⟨_, (h₂ (coprod.inl : _ ⟶ (OrderDual.toDual a) ⨿ (OrderDual.toDual b)) coprod.inr).1
        ⟨coprodIsCoprod _ _⟩⟩
    choose s hs using hs
    choose i hi using hi
    exact ⟨{ ‹PartialOrder P› with
      sup := s
      inf := i
      le_sup_left := fun a b => (hs a b).1 (Or.inl rfl)
      le_sup_right := fun a b => (hs a b).1 (Or.inr rfl)
      sup_le := fun a b c h h' => (hs a b).2 (by rintro x (rfl | rfl) <;> assumption)
      inf_le_left := fun a b => (hi a b).1 (Or.inl rfl)
      inf_le_right := fun a b => (hi a b).1 (Or.inr rfl)
      le_inf := fun a b c h h' => (hi b c).2 (by rintro x (rfl | rfl) <;> assumption) }, rfl⟩

end CombinatorialAlgebraicTopology
