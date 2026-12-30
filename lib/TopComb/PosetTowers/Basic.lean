module

public import TopComb.PersistenceModules.Basic
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Blocks and kernels of persistence modules

Direct sums, kernel inclusions and their morphisms in the block construction
of Section 3 of arXiv:2505.08755. All constructions are natural on the entire poset.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules
open scoped Classical

universe u

namespace TopComb.PosetTowers

variable {P : Type u} [Preorder P] {k : Type} [Field k]

/-- A persistence module as in Definition 5 of arXiv:2505.08755. -/
abbrev Diagram (P : Type u) [Preorder P] (k : Type) [Field k] := P ⥤ ModuleCat.{u} k

variable {X Y Z : Diagram P k}

/-- Pointwise surjectivity. -/
def Onto (f : X ⟶ Y) : Prop := ∀ s, Function.Surjective (f.app s).hom

/-- Exactness at the middle term. -/
def Exact (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∀ s, LinearMap.range (f.app s).hom = LinearMap.ker (g.app s).hom

theorem Exact.zero {f : X ⟶ Y} {g : Y ⟶ Z} (h : Exact f g) (s) (x : X.obj s) :
    (g.app s).hom ((f.app s).hom x) = 0 :=
  LinearMap.mem_ker.mp (by rw [← h s]; exact ⟨x, rfl⟩)

theorem Exact.preimage {f : X ⟶ Y} {g : Y ⟶ Z} (h : Exact f g) {s} {x : Y.obj s}
    (hx : (g.app s).hom x = 0) : ∃ y, (f.app s).hom y = x :=
  show x ∈ LinearMap.range (f.app s).hom by rw [h s]; exact hx

/-- A binary direct sum, with pairs as elements at each grade. -/
def pair (X Y : Diagram P k) : Diagram P k where
  obj s := ModuleCat.of k (X.obj s × Y.obj s)
  map f := ModuleCat.ofHom ((X.map f).hom.prodMap (Y.map f).hom)
  map_id s := by
    rw [X.map_id, Y.map_id]
    rfl
  map_comp f g := by
    rw [X.map_comp, Y.map_comp]
    rfl

/-- Horizontal concatenation. -/
def row (f : X ⟶ Z) (g : Y ⟶ Z) : pair X Y ⟶ Z :=
  homMk _ _ (fun s => (f.app s).hom.coprod (g.app s).hom) (by
    intro s t h x
    change (f.app t).hom (structureMap X h x.1) + (g.app t).hom (structureMap Y h x.2) =
      structureMap Z h ((f.app s).hom x.1 + (g.app s).hom x.2)
    rw [map_add, app_structureMap, app_structureMap])

/-- Vertical concatenation. -/
def col (f : X ⟶ Y) (g : X ⟶ Z) : X ⟶ pair Y Z :=
  homMk _ _ (fun s => (f.app s).hom.prod (g.app s).hom) (by
    intro s t h x
    exact Prod.ext (app_structureMap f h x) (app_structureMap g h x))

/-- Projection onto the first summand. -/
def fst (X Y : Diagram P k) : pair X Y ⟶ X :=
  homMk _ _ (fun _ => LinearMap.fst k _ _) fun _ _ => rfl

theorem row_val (f : X ⟶ Z) (g : Y ⟶ Z) (s) (x : X.obj s) (y : Y.obj s) :
    ((row f g).app s).hom (x, y) = (f.app s).hom x + (g.app s).hom y := rfl

theorem col_val (f : X ⟶ Y) (g : X ⟶ Z) (s) (x : X.obj s) :
    ((col f g).app s).hom x = ((f.app s).hom x, (g.app s).hom x) := rfl

theorem comp_val (f : X ⟶ Y) (g : Y ⟶ Z) (s) (x : X.obj s) :
    ((f ≫ g).app s).hom x = (g.app s).hom ((f.app s).hom x) := rfl

/-- Kernel with structure maps restricted from the source. -/
def ker (f : X ⟶ Y) : Diagram P k where
  obj s := ModuleCat.of k (LinearMap.ker (f.app s).hom)
  map {s t} h := ModuleCat.ofHom <|
    ((structureMap X (leOfHom h)).domRestrict _).codRestrict _ fun x => by
      change (f.app t).hom (structureMap X (leOfHom h) x.val) = 0
      rw [app_structureMap, LinearMap.mem_ker.mp x.property, map_zero]
  map_id s := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact structureMap_refl X s x.val
  map_comp f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact (structureMap_structureMap X (leOfHom f) (leOfHom g) x.val).symm

/-- The kernel embeds as a submodule of the source. -/
def incl (f : X ⟶ Y) : ker f ⟶ X :=
  homMk _ _ (fun s => (LinearMap.ker (f.app s).hom).subtype) fun _ _ => rfl

/-- Corestrict a morphism to a kernel. -/
def toKer (f : X ⟶ Y) (g : Y ⟶ Z) (h : ∀ s x, (g.app s).hom ((f.app s).hom x) = 0) :
    X ⟶ ker g :=
  homMk _ _ (fun s => (f.app s).hom.codRestrict _ (h s))
    fun h x => Subtype.ext (app_structureMap f h x)

theorem ker_finite (f : X ⟶ Y) (h : IsPointwiseFinite X) : IsPointwiseFinite (ker f) := by
  intro s
  have := h s
  change Module.Finite k (LinearMap.ker (f.app s).hom)
  infer_instance

end TopComb.PosetTowers
