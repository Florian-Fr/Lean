module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Chapter 4, Section 4: Colimits and limits

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 4.4, pp. 71–74: Definitions 4.33 and 4.34
and quotients of group actions as colimits.

A sink of a functor `F` with the object `L` is a cocone `c` of `F` with `c.pt = L`, and its
morphisms are `c.ι.app a`. A source of `F` is a cone `c`, with the morphisms `c.π.app a`. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v v' u u'

namespace CombinatorialAlgebraicTopology

section Limits

variable {C₁ : Type u} [Category.{v} C₁] {C₂ : Type u'} [Category.{v'} C₂] (F : C₁ ⥤ C₂)

/-- **The sinks of a functor** (p. 71): a sink of `F` consists of an object `L` and morphisms
`l a : F(a) → L` for all objects `a`, such that `l a₂ ∘ F(m) = l a₁` for all morphisms `m` from `a₁`
to `a₂`. -/
theorem section_4_4_sink (L : C₂) (l : ∀ a, F.obj a ⟶ L) :
    (∃ c : Cocone F, ∃ h : c.pt = L, ∀ a, c.ι.app a ≫ eqToHom h = l a) ↔
      ∀ {a₁ a₂ : C₁} (m : a₁ ⟶ a₂), F.map m ≫ l a₂ = l a₁ := by
  constructor
  · rintro ⟨c, rfl, h⟩ a₁ a₂ m
    rw [← h, ← h]
    exact (congrArg (F.map m ≫ ·) (Category.comp_id _)).trans
      ((c.w m).trans (Category.comp_id _).symm)
  · intro h
    exact ⟨⟨L, ⟨l, fun {a b} m => (h m).trans (Category.comp_id _).symm⟩⟩, rfl,
      fun _ => Category.comp_id _⟩

/-- **Definition 4.33** (p. 71): a sink of `F` is a colimit of `F` if and only if for every other
sink there is exactly one morphism `φ` from the object of the first one to the object of the other
one that commutes with the morphisms of the sinks. -/
theorem definition_4_33 (c : Cocone F) :
    Nonempty (IsColimit c) ↔
      ∀ c' : Cocone F, ∃! φ : c.pt ⟶ c'.pt, ∀ a, c.ι.app a ≫ φ = c'.ι.app a := by
  constructor
  · rintro ⟨h⟩ c'
    exact ⟨h.desc c', h.fac c', fun φ hφ => h.uniq c' φ hφ⟩
  · intro h
    choose φ hφ hu using h
    exact ⟨⟨φ, hφ, fun c' m hm => hu c' m hm⟩⟩

/-- **The first examples of colimits** (p. 71): a colimit of a functor on a category without objects
is the same as an initial object, and a colimit of a functor on the category with two objects and
only identity morphisms is the same as a coproduct. -/
theorem definition_4_33_examples :
    (∀ [IsEmpty C₁] (c : Cocone F), Nonempty (IsColimit c) ↔ Nonempty (IsInitial c.pt)) ∧
    ∀ {a b : C₂} (c : BinaryCofan a b), Nonempty (IsColimit c) ↔
      Nonempty (IsColimit (BinaryCofan.mk c.inl c.inr)) :=
  ⟨fun c => ⟨fun ⟨h⟩ => ⟨isColimitEquivIsInitialOfIsEmpty _ c h⟩,
      fun ⟨h⟩ => ⟨(isColimitEquivIsInitialOfIsEmpty _ c).symm h⟩⟩,
    fun c => ⟨fun ⟨h⟩ => ⟨h.ofIsoColimit (isoBinaryCofanMk c)⟩,
      fun ⟨h⟩ => ⟨h.ofIsoColimit (isoBinaryCofanMk c).symm⟩⟩⟩

/-- **The sources of a functor** (p. 74): a source of `F` consists of an object `L` and morphisms
`l a : L → F(a)` for all objects `a`, such that `F(m) ∘ l a₁ = l a₂` for all morphisms `m` from `a₁`
to `a₂`. -/
theorem section_4_4_source (L : C₂) (l : ∀ a, L ⟶ F.obj a) :
    (∃ c : Cone F, ∃ h : L = c.pt, ∀ a, eqToHom h ≫ c.π.app a = l a) ↔
      ∀ {a₁ a₂ : C₁} (m : a₁ ⟶ a₂), l a₁ ≫ F.map m = l a₂ := by
  constructor
  · rintro ⟨c, rfl, h⟩ a₁ a₂ m
    rw [← h, ← h]
    exact (congrArg (· ≫ F.map m) (Category.id_comp _)).trans
      ((c.w m).trans (Category.id_comp _).symm)
  · intro h
    exact ⟨⟨L, ⟨l, fun {a b} m => (Category.id_comp _).trans (h m).symm⟩⟩, rfl,
      fun _ => Category.id_comp _⟩

/-- **Definition 4.34** (p. 74): a source of `F` is a limit of `F` if and only if for every other
source there is exactly one morphism `φ` from the object of the other one to the object of the first
one that commutes with the morphisms of the sources. -/
theorem definition_4_34 (c : Cone F) :
    Nonempty (IsLimit c) ↔
      ∀ c' : Cone F, ∃! φ : c'.pt ⟶ c.pt, ∀ a, φ ≫ c.π.app a = c'.π.app a := by
  constructor
  · rintro ⟨h⟩ c'
    exact ⟨h.lift c', h.fac c', fun φ hφ => h.uniq c' φ hφ⟩
  · intro h
    choose φ hφ hu using h
    exact ⟨⟨φ, hφ, fun c' m hm => hu c' m hm⟩⟩

/-- **The first examples of limits** (p. 74): a limit of a functor on a category without objects is
the same as a terminal object, and a limit of a functor on the category with two objects and only
identity morphisms is the same as a product. -/
theorem definition_4_34_examples :
    (∀ [IsEmpty C₁] (c : Cone F), Nonempty (IsLimit c) ↔ Nonempty (IsTerminal c.pt)) ∧
    ∀ {a b : C₂} (c : BinaryFan a b), Nonempty (IsLimit c) ↔
      Nonempty (IsLimit (BinaryFan.mk c.fst c.snd)) :=
  ⟨fun c => ⟨fun ⟨h⟩ => ⟨isLimitEquivIsTerminalOfIsEmpty _ c h⟩,
      fun ⟨h⟩ => ⟨(isLimitEquivIsTerminalOfIsEmpty _ c).symm h⟩⟩,
    fun c => ⟨fun ⟨h⟩ => ⟨h.ofIsoLimit (isoBinaryFanMk c)⟩,
      fun ⟨h⟩ => ⟨h.ofIsoLimit (isoBinaryFanMk c).symm⟩⟩⟩

end Limits

/-! ### Quotients of group actions as colimits -/

section Quotients

variable (G : Type u) [Group G] (X : Type u) [MulAction G X]

/-- An action of a group on a set as a functor from the category of the group to **Sets**. -/
def actionFunctor : SingleObj G ⥤ Type u :=
  SingleObj.functor (X := X)
    { toFun := fun g => .of (TypeCat.ofHom (g • ·))
      map_one' := End.ext (by ext x; exact one_smul G x)
      map_mul' := fun g h => End.ext (by ext x; exact mul_smul g h x) }

/-- An action of a group on a space by continuous maps as a functor from the category of the group
to **Top**. -/
def continuousActionFunctor [TopologicalSpace X] [ContinuousConstSMul G X] :
    SingleObj G ⥤ TopCat.{u} :=
  SingleObj.functor (X := TopCat.of X)
    { toFun := fun g => .of (TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩)
      map_one' := End.ext (by ext x; exact one_smul G x)
      map_mul' := fun g h => End.ext (by ext x; exact mul_smul g h x) }

/-- The sink of the functor of an action on a set that consists of the set of the orbits and the map
that sends an element to its orbit. -/
def orbitCocone : Cocone (actionFunctor G X) where
  pt := MulAction.orbitRel.Quotient G X
  ι := { app := fun _ => TypeCat.ofHom (Quotient.mk (MulAction.orbitRel G X))
         naturality := fun _ _ g => by
          ext x
          exact Quotient.sound ⟨g, rfl⟩ }

/-- The sink of the functor of an action on a space that consists of the orbit space, with the
quotient topology, and the map that sends a point to its orbit. -/
def orbitSpaceCocone [TopologicalSpace X] [ContinuousConstSMul G X] :
    Cocone (continuousActionFunctor G X) where
  pt := TopCat.of (MulAction.orbitRel.Quotient G X)
  ι := { app := fun _ =>
          TopCat.ofHom ⟨Quotient.mk (MulAction.orbitRel G X), continuous_quotient_mk'⟩
         naturality := fun _ _ g => by
          ext x
          exact Quotient.sound ⟨g, rfl⟩ }

/-- **Quotients of group actions as colimits** (pp. 73–74): the set of the orbits of an action of a
group on a set, with the map that sends an element to its orbit, is the colimit of the functor of
the action in **Sets**, and the orbit space of an action by continuous maps on a space, with the
quotient topology, is the colimit in **Top**. -/
theorem section_4_4_quotients :
    Nonempty (IsColimit (orbitCocone G X)) ∧
      ∀ [TopologicalSpace X] [ContinuousConstSMul G X],
        Nonempty (IsColimit (orbitSpaceCocone G X)) := by
  constructor
  · refine (definition_4_33 _ _).2 fun c => ?_
    let f : X → c.pt := c.ι.app (SingleObj.star G)
    have hf : ∀ (g : G) (x : X), f (g • x) = f x := fun g x =>
      congrArg (fun t => t x) (c.w (j := SingleObj.star G) (j' := SingleObj.star G) g)
    refine ⟨TypeCat.ofHom (Quotient.lift f ?_), fun _ => rfl, fun φ hφ => ?_⟩
    · rintro _ y ⟨g, rfl⟩
      exact hf g y
    · ext x
      induction x using Quotient.inductionOn with
      | h x => exact congrArg (fun t => t x) (hφ (SingleObj.star G))
  · intro _ _
    refine (definition_4_33 _ _).2 fun c => ?_
    let f : X → c.pt := c.ι.app (SingleObj.star G)
    have hf : ∀ (g : G) (x : X), f (g • x) = f x := fun g x =>
      congrArg (fun t => t x) (c.w (j := SingleObj.star G) (j' := SingleObj.star G) g)
    refine ⟨TopCat.ofHom ⟨Quotient.lift f ?_, ?_⟩, fun _ => rfl, fun φ hφ => ?_⟩
    · rintro _ y ⟨g, rfl⟩
      exact hf g y
    · exact Continuous.quotient_lift (c.ι.app (SingleObj.star G)).hom.continuous _
    · ext x
      induction x using Quotient.inductionOn with
      | h x => exact congrArg (fun t => t x) (hφ (SingleObj.star G))

end Quotients

end CombinatorialAlgebraicTopology
