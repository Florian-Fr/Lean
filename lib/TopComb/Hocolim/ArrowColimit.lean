module

public import TopComb.Hocolim.ArrowPicture
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Colimits of diagrams over arrow pictures

The colimit of a diagram of spaces over an arrow picture is the disjoint union of the spaces, glued
along the maps of all arrows. It agrees with the colimit of the diagram over the nerve
(`TopComb.ArrowPicture.Diagram.colimHomeomorph`). For the diagram given by a functor on a small
category it is the colimit of the functor (`TopComb.ArrowPicture.isColimitCocone`), and for an
action of a group `G` on a space `X`, as a diagram over `G`, it is the orbit space `X/G`
(`TopComb.ArrowPicture.colimActionHomeomorph`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Sections 15.1.1, 15.1.2.
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory Opposite Topology TopComb.TrispDiagram

namespace TopComb.ArrowPicture

variable {A : ArrowPicture.{u}}

namespace Diagram

variable (D : A.Diagram TopCat.{u})

/-- The identifications `x ∼ D(α)(x)` along all arrows `α`. -/
inductive ColimRel : (Σ a, D.obj a) → (Σ a, D.obj a) → Prop where
  | mk {a b : A.Obj} (α : A.Hom a b) (x : D.obj a) : ColimRel ⟨a, x⟩ ⟨b, D.map α x⟩

/-- **The colimit of a diagram of spaces over an arrow picture**: the disjoint union of the spaces,
glued along the maps of all arrows. -/
def colim : TopCat.{u} := TopCat.of (Quot (ColimRel D))

/-- The canonical map of the space at an object to the colimit. -/
def colimι (a : A.Obj) : D.obj a ⟶ D.colim :=
  TopCat.ofHom ⟨fun x => Quot.mk _ ⟨a, x⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

theorem map_colimι {a b : A.Obj} (α : A.Hom a b) : D.map α ≫ D.colimι b = D.colimι a := by
  ext x
  exact (Quot.sound (ColimRel.mk α x)).symm

/-- The canonical maps to the colimit of the diagram over the nerve are compatible with all
arrows. -/
theorem map_colimι_vertexOf {a b : A.Obj} (α : A.Hom a b) :
    D.map α ≫ TrispDiagram.colimι D.toTrisp (vertexOf b) =
      TrispDiagram.colimι D.toTrisp (vertexOf a) := by
  rw [← toTrisp_map_arrowEdge]
  exact TrispDiagram.map_colimι D.toTrisp (arrowEdge α)

variable {D}

/-- Maps that are compatible with all arrows are compatible with all edges of the nerve. -/
theorem edgeMap_comp {C : Type v} [Category.{w} C] {D : A.Diagram C} {Z : C}
    (g : ∀ a, D.obj a ⟶ Z) (hg : ∀ {a b : A.Obj} (α : A.Hom a b), D.map α ≫ g b = g a)
    {v w : A.nerve.Simplex 0} (e : A.nerve.Edge v w) :
    D.edgeMap e ≫ g (Chain.obj w 0) = g (Chain.obj v 0) := by
  have key : ∀ {a b : A.Obj} (h : a = b), eqToHom (congrArg D.obj h) ≫ g b = g a := by
    rintro a _ rfl
    exact Category.id_comp _
  have hv := congrArg (fun c : A.Chain 0 => c.obj 0) (e.2.1.symm.trans (vertex_eq_vertexOf e.1 0))
  have hw := congrArg (fun c : A.Chain 0 => c.obj 0) ((vertex_eq_vertexOf e.1 1).symm.trans e.2.2)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (key hw)))).trans ?_
  exact (congrArg (_ ≫ ·) (hg _)).trans (key hv)

/-- **The universal property of the colimit over the nerve**, in terms of the arrow picture. -/
def nerveColimDesc {Z : TopCat.{u}} (g : ∀ a, D.obj a ⟶ Z)
    (hg : ∀ {a b : A.Obj} (α : A.Hom a b), D.map α ≫ g b = g a) :
    TrispDiagram.colim D.toTrisp ⟶ Z :=
  TrispDiagram.colimDesc (D := D.toTrisp) (fun v => g (Chain.obj v 0)) fun e => edgeMap_comp g hg e

@[simp]
theorem nerveColimDesc_colimι {Z : TopCat.{u}} (g : ∀ a, D.obj a ⟶ Z)
    (hg : ∀ {a b : A.Obj} (α : A.Hom a b), D.map α ≫ g b = g a) (a : A.Obj) (x : D.obj a) :
    nerveColimDesc g hg (TrispDiagram.colimι D.toTrisp (vertexOf a) x) = g a x := rfl

theorem exists_colimι_vertexOf (z : TrispDiagram.colim D.toTrisp) :
    ∃ (a : A.Obj) (x : D.obj a), TrispDiagram.colimι D.toTrisp (vertexOf a) x = z := by
  obtain ⟨v, x, rfl⟩ := TrispDiagram.exists_colimι D.toTrisp z
  obtain ⟨a, rfl⟩ := vertexEquiv.surjective v
  exact ⟨a, x, rfl⟩

variable (D) in
/-- **The colimit of a diagram over an arrow picture** agrees with the colimit of the diagram over
the nerve. -/
def colimHomeomorph : TrispDiagram.colim D.toTrisp ≃ₜ D.colim where
  toFun := nerveColimDesc D.colimι D.map_colimι
  invFun := Quot.lift (fun p => TrispDiagram.colimι D.toTrisp (vertexOf p.1) p.2) (by
    rintro _ _ ⟨α, x⟩
    exact (ConcreteCategory.congr_hom (D.map_colimι_vertexOf α) x).symm)
  left_inv z := by
    obtain ⟨a, x, rfl⟩ := exists_colimι_vertexOf z
    rfl
  right_inv z := by
    obtain ⟨⟨a, x⟩, rfl⟩ := Quot.exists_rep z
    rfl
  continuous_toFun := (nerveColimDesc D.colimι D.map_colimι).hom.continuous
  continuous_invFun := continuous_quot_lift _
    (continuous_sigma fun a => (TrispDiagram.colimι D.toTrisp (vertexOf a)).hom.continuous)

@[simp]
theorem colimHomeomorph_colimι (a : A.Obj) (x : D.obj a) :
    colimHomeomorph D (TrispDiagram.colimι D.toTrisp (vertexOf a) x) = D.colimι a x := rfl

end Diagram

open Diagram

/-! ### Functors on small categories -/

section Functor

variable {J : Type u} [SmallCategory J] (F : J ⥤ TopCat.{u})

/-- The cocone of a functor on the colimit of the diagram over the nerve. -/
def cocone : Limits.Cocone F where
  pt := TrispDiagram.colim (ofFunctor F).toTrisp
  ι :=
    { app := fun j => TrispDiagram.colimι (ofFunctor F).toTrisp (vertexOf (A := ofCategory J) j)
      naturality := fun i j f =>
        (map_colimι_vertexOf (ofFunctor F) (a := i) (b := j) f).trans (Category.comp_id _).symm }

/-- **The colimit of the diagram given by a functor is the colimit of the functor.** -/
def isColimitCocone : Limits.IsColimit (cocone F) where
  desc s := nerveColimDesc (D := ofFunctor F) s.ι.app fun α =>
    (s.ι.naturality α).trans (Category.comp_id _)
  fac s j := rfl
  uniq s m hm := by
    ext z
    obtain ⟨a, x, rfl⟩ := exists_colimι_vertexOf (D := ofFunctor F) z
    exact ConcreteCategory.congr_hom (hm a) x

end Functor

/-! ### Group actions -/

section Action

/-- **A group (or monoid) as an arrow picture**: one object, with an arrow for every element; the
composition of the arrows `g`, `h` is the product `h * g`. This is the category with one object that
is given by the group. -/
@[simps]
def ofGroup (G : Type u) [Monoid G] : ArrowPicture.{u} where
  Obj := PUnit
  Hom _ _ := G
  comp g h := some (h * g)

variable (G : Type u) [Group G] (X : Type u) [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- **The diagram of a group action**: the space at the object is `X`, and the map of an arrow is
the action of the group element. -/
def actionDiagram : (ofGroup G).Diagram TopCat.{u} where
  obj _ := TopCat.of X
  map g := TopCat.ofHom ⟨fun x => (show G from g) • x, continuous_const_smul _⟩
  map_comp {_ _ _ g h k} H := by
    obtain rfl : (show G from h) * (show G from g) = k := Option.some.inj H
    ext x
    exact (mul_smul (show G from h) (show G from g) x).symm

/-- The diagram over the nerve of `G` given by an action of `G`. -/
abbrev actionTrispDiagram : TrispDiagram (ofGroup G).nerve TopCat.{u} := (actionDiagram G X).toTrisp

/-- The map of the colimit to the orbit space. -/
def colimToOrbits :
    TrispDiagram.colim (actionTrispDiagram G X) ⟶ TopCat.of (MulAction.orbitRel.Quotient G X) :=
  nerveColimDesc (D := actionDiagram G X)
    (fun _ => TopCat.ofHom ⟨Quotient.mk _, continuous_quot_mk⟩) fun g => by
      ext x
      exact Quotient.sound (s := MulAction.orbitRel G X) ⟨g, rfl⟩

/-- **The colimit of the diagram of a group action is the orbit space.** -/
def colimActionHomeomorph :
    TrispDiagram.colim (actionTrispDiagram G X) ≃ₜ MulAction.orbitRel.Quotient G X where
  toFun := colimToOrbits G X
  invFun := Quotient.lift (s := MulAction.orbitRel G X)
    (fun x => TrispDiagram.colimι (actionTrispDiagram G X)
      (vertexOf (A := ofGroup G) PUnit.unit) x) (by
    rintro _ y ⟨g, rfl⟩
    exact ConcreteCategory.congr_hom (map_colimι_vertexOf (actionDiagram G X)
      (a := PUnit.unit) (b := PUnit.unit) g) y)
  left_inv z := by
    obtain ⟨a, x, rfl⟩ := exists_colimι_vertexOf (D := actionDiagram G X) z
    rfl
  right_inv z := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    rfl
  continuous_toFun := (colimToOrbits G X).hom.continuous
  continuous_invFun := Continuous.quotient_lift (TrispDiagram.colimι (actionTrispDiagram G X)
    (vertexOf (A := ofGroup G) PUnit.unit)).hom.continuous _

/-- The homeomorphism takes the class of a point to its orbit. -/
theorem colimActionHomeomorph_colimι (x : X) :
    colimActionHomeomorph G X (TrispDiagram.colimι (actionTrispDiagram G X)
      (vertexOf (A := ofGroup G) PUnit.unit) x) =
      Quotient.mk (MulAction.orbitRel G X) x := rfl

end Action

end TopComb.ArrowPicture
