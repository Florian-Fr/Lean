module

public import TopComb.AcyclicCat.Intervals

/-!
# Chapter 10, Section 4: Intervals in acyclic categories

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 10.4, pp. 161–166.

The interval of a morphism `m` is Mathlib's category `Factorisation m`: its objects are the
factorizations `m = ι ≫ π`, and its morphisms are the morphisms between the middle objects that
commute with both factors. The category of intervals `I(C)` is `IntervalCat C`.

**Direction.** Compositions are written in the order of the arrows: `m₁ ≫ m₂` is `m₂ ∘ m₁`. In a
poset `x ≤ y` means that there is a morphism `x ⟶ y`, so the interval of a morphism `x ⟶ y` of a
poset is `Set.Icc x y`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopComb TopComb.AcyclicCat

universe v u

namespace CombinatorialAlgebraicTopology

variable {C : Type u} [Category.{v} C] {x y : C}

/-- **Definition 10.13** (p. 162), the objects. The objects of the interval of `m` are the pairs
`(m₁, m₂)` of morphisms with the composition `m`. -/
theorem definition_10_13_objects (m : x ⟶ y) :
    ∃ e : Factorisation m ≃ {p : Σ z, (x ⟶ z) × (z ⟶ y) // p.2.1 ≫ p.2.2 = m},
      ∀ d, (e d).1 = ⟨d.mid, d.ι, d.π⟩ :=
  ⟨factorisationEquivPairs m, fun _ => rfl⟩

/-- **Definition 10.13** (p. 162), the morphisms. The morphisms from `(m₁, m₂)` to `(m₁', m₂')` are
given by the morphisms `α` with `m₁ ≫ α = m₁'` and `α ≫ m₂' = m₂`. -/
theorem definition_10_13_morphisms {m : x ⟶ y} (d d' : Factorisation m) :
    ∃ e : (d ⟶ d') ≃ {α : d.mid ⟶ d'.mid // d.ι ≫ α = d'.ι ∧ α ≫ d'.π = d.π},
      ∀ f, (e f).1 = f.h :=
  ⟨factorisationHomEquiv d d', fun _ => rfl⟩

/-- **Display (10.8)** (p. 163), the composition. The composition in the interval is that of `C`. -/
theorem display_10_8 {m : x ⟶ y} {d₁ d₂ d₃ : Factorisation m} (f : d₁ ⟶ d₂) (g : d₂ ⟶ d₃) :
    (f ≫ g).h = f.h ≫ g.h ∧ (𝟙 d₁ : d₁ ⟶ d₁).h = 𝟙 d₁.mid := ⟨rfl, rfl⟩

/-- The text after **Definition 10.13** (p. 163): the pair `(𝟙 x, m)` is an initial object of the
interval of `m`, and `(m, 𝟙 y)` is a terminal object. -/
theorem definition_10_13_bounds (m : x ⟶ y) :
    Nonempty (IsInitial (⟨x, 𝟙 x, m, Category.id_comp m⟩ : Factorisation m)) ∧
      Nonempty (IsTerminal (⟨y, m, 𝟙 y, Category.comp_id m⟩ : Factorisation m)) :=
  ⟨⟨IsInitial.ofUniqueHom (fun d => ⟨d.ι, Category.id_comp _, d.ι_π⟩) fun _ f =>
      Factorisation.Hom.ext ((Category.id_comp _).symm.trans f.ι_h)⟩,
    ⟨IsTerminal.ofUniqueHom (fun d => ⟨d.π, d.ι_π, Category.comp_id _⟩) fun _ f =>
      Factorisation.Hom.ext ((Category.comp_id _).symm.trans f.h_π)⟩⟩

/-- The text before **Definition 10.13** (p. 161): for a poset the interval of the morphism `x ⟶ y`
is the closed interval between `x` and `y`. -/
theorem definition_10_13_posets {P : Type*} [PartialOrder P] {x y : P} (m : x ⟶ y) :
    ∃ e : Factorisation m ≌ Set.Icc x y, e.functor.IsIso ∧
      ∀ d, (e.functor.obj d : P) = d.mid :=
  ⟨factorisationEquivIcc m, isIso_of_isEquivalence _, fun _ => rfl⟩

/-- **Proposition 10.14** (p. 163). The interval of a morphism of an acyclic category is an acyclic
category. -/
theorem proposition_10_14 [IsAcyclicCat C] (m : x ⟶ y) : IsAcyclicCat (Factorisation m) :=
  inferInstance

/-- **Display (10.9)** (p. 163). The interval of `m` in the opposite category is isomorphic to the
opposite of the interval of `m`; the isomorphism exchanges the two factors. -/
theorem display_10_9 [IsAcyclicCat C] (m : x ⟶ y) :
    ∃ F : Factorisation m.op ⥤ (Factorisation m)ᵒᵖ, F.IsIso ∧
      ∀ d, (F.obj d).unop = ⟨d.mid.unop, d.π.unop, d.ι.unop, congrArg Quiver.Hom.unop d.ι_π⟩ :=
  ⟨(factorisationOpEquiv m).functor, isIso_of_isEquivalence _, fun _ => rfl⟩

/-- **Proposition 10.15** (p. 164). Let `t` be a terminal object of an acyclic category and
`m : x ⟶ t`. Then the interval of `m` is isomorphic to the category of the objects that `x` has
morphisms to; the isomorphism sends `(m₁, m₂)` to `m₁`. In the notation of the book this category is
`C_{≤ x} = (x ↓ C)`. -/
theorem proposition_10_15 [IsAcyclicCat C] {t : C} (ht : IsTerminal t) (m : x ⟶ t) :
    ∃ F : Factorisation m ⥤ Under x, F.IsIso ∧ ∀ d, F.obj d = Under.mk d.ι :=
  ⟨(factorisationEquivUnder ht m).functor, isIso_of_isEquivalence _, fun _ => rfl⟩

/-- The text after **Proposition 10.15** (p. 164): for an initial object `s` and `m : s ⟶ y`, the
interval of `m` is isomorphic to the category of the objects with morphisms to `y`. -/
theorem proposition_10_15_initial [IsAcyclicCat C] {s : C} (hs : IsInitial s) (m : s ⟶ y) :
    ∃ F : Factorisation m ⥤ Over y, F.IsIso ∧ ∀ d, F.obj d = Over.mk d.π :=
  ⟨(factorisationEquivOver hs m).functor, isIso_of_isEquivalence _, fun _ => rfl⟩

/-- **Definition 10.16** (p. 164), the objects. The objects of `I(C)` are the morphisms of `C`. -/
theorem definition_10_16_objects (C : Type u) [Category.{v} C] :
    ∃ e : IntervalCat C ≃ Σ x y : C, x ⟶ y, ∀ m, e m = ⟨m.left, m.right, m.hom⟩ :=
  ⟨{ toFun := fun m => ⟨m.left, m.right, m.hom⟩
     invFun := fun m => ⟨m.2.2⟩ }, fun _ => rfl⟩

/-- **Definition 10.16** (p. 164), the morphisms. The morphisms from `m₁` to `m₂` in `I(C)` are
given by the pairs `(α, β)` with `m₂ = β ∘ m₁ ∘ α`. -/
theorem definition_10_16_morphisms (m₁ m₂ : IntervalCat C) :
    ∃ e : (m₁ ⟶ m₂) ≃ {p : (m₂.left ⟶ m₁.left) × (m₁.right ⟶ m₂.right) //
      p.1 ≫ m₁.hom ≫ p.2 = m₂.hom}, ∀ f, (e f).1 = (f.left, f.right) :=
  ⟨IntervalCat.homEquiv m₁ m₂, fun _ => rfl⟩

/-- **Definition 10.16** (p. 165), the composition. The composition of `(α₁, β₁)` and `(α₂, β₂)` is
`(α₁ ∘ α₂, β₂ ∘ β₁)`. -/
theorem definition_10_16_composition {m₁ m₂ m₃ : IntervalCat C} (f : m₁ ⟶ m₂) (g : m₂ ⟶ m₃) :
    (f ≫ g).left = g.left ≫ f.left ∧ (f ≫ g).right = f.right ≫ g.right := ⟨rfl, rfl⟩

/-- The text after **Definition 10.16** (p. 165): for a poset, `I(C)` is the poset of all closed
intervals. In the direction used here they are ordered by inclusion. -/
theorem definition_10_16_posets (P : Type*) [PartialOrder P] :
    (∃ F : IntervalCat P ⥤ NonemptyInterval P, F.IsIso ∧
      ∀ m, F.obj m = ⟨(m.left, m.right), leOfHom m.hom⟩) ∧
        ∀ i j : NonemptyInterval P, i ≤ j ↔ Set.Icc i.fst i.snd ⊆ Set.Icc j.fst j.snd :=
  ⟨⟨(intervalCatEquiv P).functor, isIso_of_isEquivalence _, fun _ => rfl⟩, fun i _ =>
    ⟨fun h => Set.Icc_subset_Icc h.1 h.2, fun h => ⟨(h (Set.left_mem_Icc.2 i.fst_le_snd)).1,
      (h (Set.right_mem_Icc.2 i.fst_le_snd)).2⟩⟩⟩

/-- **Proposition 10.17** (p. 165). The category of intervals of an acyclic category is acyclic. -/
theorem proposition_10_17 [IsAcyclicCat C] : IsAcyclicCat (IntervalCat C) := inferInstance

/-- **Definition 10.18** (p. 165). There is a functor `Int : I(C) → AC` that sends every morphism
`m` of `C` to its interval and a morphism `(α, β)` to the functor `intMap (α, β)`, which is
described by `display_10_10` and `display_10_11`. -/
theorem definition_10_18 (C : Type u) [Category.{v} C] [IsAcyclicCat C] :
    ∃ Int : IntervalCat C ⥤ AC.{max u v, max u v},
      ∃ h : ∀ m, Int.obj m = AC.of (Factorisation m.hom),
        ∀ (m₁ m₂ : IntervalCat C) (f : m₁ ⟶ m₂), Int.map f =
          eqToHom (h m₁) ≫ ObjectProperty.homMk (intMap f).toCatHom ≫ eqToHom (h m₂).symm :=
  ⟨intFunctor C, fun _ => rfl, fun _ _ f =>
    ((Category.id_comp _).trans (Category.comp_id ((intFunctor C).map f))).symm⟩

/-- **Display (10.10)** (p. 166). On objects, `Int (α, β)` sends `(γ₁, γ₂)` to `(γ₁ ∘ α, β ∘ γ₂)`.
-/
theorem display_10_10 {m₁ m₂ : IntervalCat C} (f : m₁ ⟶ m₂) (d : Factorisation m₁.hom) :
    ((intMap f).obj d).mid = d.mid ∧ ((intMap f).obj d).ι = f.left ≫ d.ι ∧
      ((intMap f).obj d).π = d.π ≫ f.right := ⟨rfl, rfl, rfl⟩

/-- **Display (10.11)** (p. 166). On morphisms, `Int (α, β)` keeps the morphism `τ` between the
middle objects. -/
theorem display_10_11 {m₁ m₂ : IntervalCat C} (f : m₁ ⟶ m₂) {d d' : Factorisation m₁.hom}
    (g : d ⟶ d') : ((intMap f).map g).h = g.h := rfl

end CombinatorialAlgebraicTopology
