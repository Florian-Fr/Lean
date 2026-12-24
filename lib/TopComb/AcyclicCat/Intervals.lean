module

public import TopComb.AcyclicCat.Nerve
public import Mathlib.CategoryTheory.Category.Factorisation
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.Order.Interval.Basic

/-!
# Intervals in acyclic categories

The *interval* of a morphism `m` of a category is the category of factorizations of `m`, Mathlib's
`CategoryTheory.Factorisation m`; for posets this is the closed interval between two elements. The
intervals of a category form a category themselves (D. Kozlov, *Combinatorial Algebraic
Topology*, Section 10.4).

**Direction.** A factorization of `m : x ⟶ y` is a pair `x ⟶ z ⟶ y`, written `m = ι ≫ π` in the
order of the arrows. With the convention that `x ≤ z` means that there is an arrow `x ⟶ z`, the
interval of a morphism of a poset is `Set.Icc x y`.

## Main definitions and results

* `Factorisation m` is acyclic for a morphism `m` of an acyclic category; it has an initial and a
  terminal object by Mathlib.
* `TopComb.AcyclicCat.factorisationOpEquiv`: the interval of `m.op` is the opposite of that of `m`.
* `TopComb.AcyclicCat.factorisationEquivUnder`: for a morphism `m : x ⟶ t` to a terminal object the
  interval is the category `Under x` of arrows from `x`; `factorisationEquivOver` is the dual.
* `TopComb.AcyclicCat.factorisationEquivIcc`: for posets the interval is `Set.Icc x y`.
* `TopComb.AcyclicCat.IntervalCat`: the category of intervals: its objects are the morphisms of `C`,
  its arrows from `m₁` to `m₂` are the pairs `(α, β)` with `m₂ = α ≫ m₁ ≫ β`. It is acyclic if `C`
  is acyclic; for posets it is the poset of closed intervals ordered by inclusion
  (`intervalCatEquiv`).
* `TopComb.AcyclicCat.intFunctor`: the functor that sends `m` to its interval.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u v' u'

namespace TopComb.AcyclicCat

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

section Interval

variable {x y : C}

/-- The objects of the interval of `m` are the pairs of composable arrows with composition `m`. -/
def factorisationEquivPairs (m : x ⟶ y) :
    Factorisation m ≃ {p : Σ z, (x ⟶ z) × (z ⟶ y) // p.2.1 ≫ p.2.2 = m} where
  toFun d := ⟨⟨d.mid, d.ι, d.π⟩, d.ι_π⟩
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩

/-- The arrows of the interval of `m` are given by the arrows `α` between the middle objects with
two commutative triangles. -/
def factorisationHomEquiv {m : x ⟶ y} (d e : Factorisation m) :
    (d ⟶ e) ≃ {α : d.mid ⟶ e.mid // d.ι ≫ α = e.ι ∧ α ≫ e.π = d.π} where
  toFun f := ⟨f.h, f.ι_h, f.h_π⟩
  invFun α := ⟨α.1, α.2.1, α.2.2⟩

/-- An isomorphism in the interval of a morphism, given by an isomorphism of the middle objects. -/
def factorisationIsoMk {m : x ⟶ y} {d e : Factorisation m} (i : d.mid ≅ e.mid)
    (h₁ : d.ι ≫ i.hom = e.ι) (h₂ : i.hom ≫ e.π = d.π) : d ≅ e where
  hom := ⟨i.hom, h₁, h₂⟩
  inv := ⟨i.inv, by rw [← h₁, Category.assoc, i.hom_inv_id, Category.comp_id],
    by rw [← h₂, i.inv_hom_id_assoc]⟩
  hom_inv_id := Factorisation.Hom.ext i.hom_inv_id
  inv_hom_id := Factorisation.Hom.ext i.inv_hom_id

/-- The interval of a morphism of an acyclic category is an acyclic category. -/
instance [IsAcyclicCat C] (m : x ⟶ y) : IsAcyclicCat (Factorisation m) where
  end_eq_id f := Factorisation.Hom.ext (IsAcyclicCat.end_eq_id f.h)
  obj_eq {d e} f g := by
    obtain ⟨z, ι, π, rfl⟩ := d
    obtain ⟨z', ι', π', h⟩ := e
    obtain rfl : z = z' := IsAcyclicCat.obj_eq f.h g.h
    have hf : f.h = 𝟙 _ := IsAcyclicCat.end_eq_id f.h
    have h₁ := f.ι_h
    have h₂ := f.h_π
    rw [hf] at h₁ h₂
    obtain rfl : ι = ι' := by simpa using h₁
    obtain rfl : π' = π := by simpa using h₂
    rfl

/-- The interval of `m` in the opposite category is the opposite of the interval of `m`. -/
def factorisationOpEquiv (m : x ⟶ y) : Factorisation m.op ≌ (Factorisation m)ᵒᵖ where
  functor :=
    { obj := fun d => op ⟨d.mid.unop, d.π.unop, d.ι.unop, congrArg Quiver.Hom.unop d.ι_π⟩
      map := fun f => Quiver.Hom.op ⟨f.h.unop, congrArg Quiver.Hom.unop f.h_π,
        congrArg Quiver.Hom.unop f.ι_h⟩ }
  inverse :=
    { obj := fun d => ⟨op d.unop.mid, d.unop.π.op, d.unop.ι.op, congrArg Quiver.Hom.op d.unop.ι_π⟩
      map := fun f => ⟨f.unop.h.op, congrArg Quiver.Hom.op f.unop.h_π,
        congrArg Quiver.Hom.op f.unop.ι_h⟩ }
  unitIso := NatIso.ofComponents fun d => Iso.refl _
  counitIso := NatIso.ofComponents fun d => Iso.refl _

/-- For a morphism `m : x ⟶ t` to a terminal object, the interval of `m` is the category of arrows
from `x`: the second factor is determined by the first. -/
def factorisationEquivUnder (hy : IsTerminal y) (m : x ⟶ y) : Factorisation m ≌ Under x where
  functor :=
    { obj := fun d => Under.mk d.ι
      map := fun f => Under.homMk f.h f.ι_h }
  inverse :=
    { obj := fun f => ⟨f.right, f.hom, hy.from _, hy.hom_ext _ _⟩
      map := fun g => ⟨g.right, Under.w g, hy.hom_ext _ _⟩ }
  unitIso := NatIso.ofComponents (fun d =>
    factorisationIsoMk (Iso.refl _) (Category.comp_id _) (hy.hom_ext _ _)) fun f =>
      Factorisation.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents fun f => Under.isoMk (Iso.refl _)
  functor_unitIso_comp d := Under.UnderMorphism.ext (Category.id_comp _)

/-- For a morphism `m : s ⟶ y` from an initial object, the interval of `m` is the category of arrows
to `y`. -/
def factorisationEquivOver (hx : IsInitial x) (m : x ⟶ y) : Factorisation m ≌ Over y where
  functor :=
    { obj := fun d => Over.mk d.π
      map := fun f => Over.homMk f.h f.h_π }
  inverse :=
    { obj := fun f => ⟨f.left, hx.to _, f.hom, hx.hom_ext _ _⟩
      map := fun g => ⟨g.left, hx.hom_ext _ _, Over.w g⟩ }
  unitIso := NatIso.ofComponents (fun d =>
    factorisationIsoMk (Iso.refl _) (hx.hom_ext _ _) (Category.id_comp _)) fun f =>
      Factorisation.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents fun f => Over.isoMk (Iso.refl _)
  functor_unitIso_comp d := Over.OverMorphism.ext (Category.id_comp _)

/-- For a poset, the interval of the arrow `x ⟶ y` is the closed interval between `x` and `y`. -/
def factorisationEquivIcc {P : Type*} [PartialOrder P] {x y : P} (m : x ⟶ y) :
    Factorisation m ≌ Set.Icc x y where
  functor :=
    { obj := fun d => ⟨d.mid, leOfHom d.ι, leOfHom d.π⟩
      map := fun f => homOfLE (leOfHom f.h) }
  inverse :=
    { obj := fun z => ⟨z, homOfLE z.2.1, homOfLE z.2.2, Subsingleton.elim _ _⟩
      map := fun f => ⟨homOfLE (leOfHom f), Subsingleton.elim _ _, Subsingleton.elim _ _⟩ }
  unitIso := NatIso.ofComponents (fun d =>
    factorisationIsoMk (Iso.refl _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) fun f =>
      Factorisation.Hom.ext (Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents fun f => Iso.refl _

end Interval

section IntervalCat

/-- The objects of the **category of intervals** of `C`: the morphisms of `C`. -/
structure IntervalCat (C : Type u) [Category.{v} C] : Type max u v where
  /-- The source of the morphism. -/
  {left : C}
  /-- The target of the morphism. -/
  {right : C}
  /-- The morphism. -/
  hom : left ⟶ right

namespace IntervalCat

/-- An arrow from `m₁` to `m₂` in the category of intervals is a pair `(α, β)` with
`m₂ = α ≫ m₁ ≫ β`; in the notation of the book, `m₂ = β ∘ m₁ ∘ α`. -/
@[ext]
protected structure Hom (m₁ m₂ : IntervalCat C) : Type v where
  /-- The arrow `α` between the sources. -/
  left : m₂.left ⟶ m₁.left
  /-- The arrow `β` between the targets. -/
  right : m₁.right ⟶ m₂.right
  /-- The trapezoid commutes. -/
  w : left ≫ m₁.hom ≫ right = m₂.hom

/-- The category of intervals; the composition of `(α₁, β₁)` and `(α₂, β₂)` is
`(α₂ ≫ α₁, β₁ ≫ β₂)`. -/
@[simps]
instance : Category (IntervalCat C) where
  Hom m₁ m₂ := IntervalCat.Hom m₁ m₂
  id m := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp f g := ⟨g.left ≫ f.left, f.right ≫ g.right, by
    rw [← g.w, ← f.w]
    simp only [Category.assoc]⟩
  id_comp f := IntervalCat.Hom.ext (Category.comp_id _) (Category.id_comp _)
  comp_id f := IntervalCat.Hom.ext (Category.id_comp _) (Category.comp_id _)
  assoc f g h := IntervalCat.Hom.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _)

/-- The arrows of the category of intervals, as pairs `(α, β)` of arrows of `C`. -/
def homEquiv (m₁ m₂ : IntervalCat C) :
    (m₁ ⟶ m₂) ≃ {p : (m₂.left ⟶ m₁.left) × (m₁.right ⟶ m₂.right) //
      p.1 ≫ m₁.hom ≫ p.2 = m₂.hom} where
  toFun f := ⟨⟨f.left, f.right⟩, f.w⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩

end IntervalCat

/-- The category of intervals of an acyclic category is acyclic. -/
instance [IsAcyclicCat C] : IsAcyclicCat (IntervalCat C) where
  end_eq_id f := IntervalCat.Hom.ext (IsAcyclicCat.end_eq_id f.left)
    (IsAcyclicCat.end_eq_id f.right)
  obj_eq {m₁ m₂} f g := by
    obtain ⟨m₁⟩ := m₁
    obtain ⟨m₂⟩ := m₂
    rename_i a b a' b'
    obtain rfl : a' = a := IsAcyclicCat.obj_eq f.left g.left
    obtain rfl : b = b' := IsAcyclicCat.obj_eq f.right g.right
    have h₁ : f.left = 𝟙 _ := IsAcyclicCat.end_eq_id f.left
    have h₂ : f.right = 𝟙 _ := IsAcyclicCat.end_eq_id f.right
    have h := f.w
    rw [h₁, h₂] at h
    obtain rfl : m₁ = m₂ := by simpa using h
    rfl

/-- **For a poset, the category of intervals is the poset of all closed intervals** `[x, y]` with
`x ≤ y`, ordered by inclusion. In the book, where the order of the poset and of its intervals is the
opposite one, this is the reverse inclusion. -/
def intervalCatEquiv (P : Type*) [PartialOrder P] : IntervalCat P ≌ NonemptyInterval P where
  functor :=
    { obj := fun m => ⟨(m.left, m.right), leOfHom m.hom⟩
      map := fun f => homOfLE ⟨leOfHom f.left, leOfHom f.right⟩ }
  inverse :=
    { obj := fun i => ⟨homOfLE i.fst_le_snd⟩
      map := fun f => ⟨homOfLE (leOfHom f).1, homOfLE (leOfHom f).2, Subsingleton.elim _ _⟩ }
  unitIso := NatIso.ofComponents (fun m => Iso.refl _) fun _ =>
    IntervalCat.Hom.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents fun i => Iso.refl _

end IntervalCat

section Int

/-- The functor from the interval of `m₁` to the interval of `m₂` induced by an arrow
`(α, β) : m₁ ⟶ m₂` of the category of intervals. It sends `(γ₁, γ₂)` to `(α ≫ γ₁, γ₂ ≫ β)` and keeps
the arrows between the middle objects. -/
@[simps]
def intMap {m₁ m₂ : IntervalCat C} (f : m₁ ⟶ m₂) :
    Factorisation m₁.hom ⥤ Factorisation m₂.hom where
  obj d := ⟨d.mid, f.left ≫ d.ι, d.π ≫ f.right, by
    rw [Category.assoc, d.ι_π_assoc]
    exact f.w⟩
  map g := ⟨g.h, by rw [Category.assoc, g.ι_h], by rw [← Category.assoc, g.h_π]⟩

/-- The functor `intMap` of an identity is isomorphic to the identity. -/
def intMapId (m : IntervalCat C) : intMap (𝟙 m) ≅ 𝟭 (Factorisation m.hom) :=
  NatIso.ofComponents (fun _ => factorisationIsoMk (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _))
    ((Category.id_comp _).trans (Category.comp_id _).symm)) fun _ =>
    Factorisation.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The functor `intMap` of a composition is isomorphic to the composition. -/
def intMapComp {m₁ m₂ m₃ : IntervalCat C} (f : m₁ ⟶ m₂) (g : m₂ ⟶ m₃) :
    intMap (f ≫ g) ≅ intMap f ⋙ intMap g :=
  NatIso.ofComponents (fun _ => factorisationIsoMk (Iso.refl _)
    ((Category.comp_id _).trans (Category.assoc _ _ _))
    ((Category.id_comp _).trans (Category.assoc _ _ _))) fun _ =>
    Factorisation.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- **The structural functor of the category of intervals**: it sends a morphism `m` of an acyclic
category to its interval, and `(α, β)` to the functor `intMap (α, β)`. -/
def intFunctor (C : Type u) [Category.{v} C] [IsAcyclicCat C] :
    IntervalCat C ⥤ AC.{max u v, max u v} where
  obj m := AC.of (Factorisation m.hom)
  map f := ObjectProperty.homMk (intMap f).toCatHom
  map_id m := ObjectProperty.hom_ext _ (Cat.Hom.ext
    (functor_eq_of_iso (D := Factorisation m.hom) (intMapId m)))
  map_comp {_ _ m} f g := ObjectProperty.hom_ext _ (Cat.Hom.ext
    (functor_eq_of_iso (D := Factorisation m.hom) (intMapComp f g)))

end Int

section Product

/-- The product of two categories with at most one arrow between any two objects has the same
property. -/
instance [Quiver.IsThin C] [Quiver.IsThin D] : Quiver.IsThin (C × D) := fun _ _ =>
  ⟨fun _ _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- The poset of the objects of a product of acyclic categories is the product of the posets of
the objects. In particular, products of posets as categories and as posets agree. -/
def objectsProdOrderIso [IsAcyclicCat C] [IsAcyclicCat D] :
    Objects (C × D) ≃o Objects C × Objects D where
  toFun x := (⟨x.obj.1⟩, ⟨x.obj.2⟩)
  invFun x := ⟨(x.1.obj, x.2.obj)⟩
  map_rel_iff' := ⟨fun ⟨⟨f⟩, ⟨g⟩⟩ => ⟨(f, g)⟩, fun ⟨f⟩ => ⟨⟨f.1⟩, ⟨f.2⟩⟩⟩

end Product

end TopComb.AcyclicCat
