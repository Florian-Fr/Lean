module

public import TopComb.Graph.LoopGraph
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# The category of graphs with loops

* `TopComb.LoopGraphCat`: the category whose objects are the graphs with loops allowed
  (`TopComb.LoopGraph`) and whose morphisms are the graph homomorphisms.
* `LoopGraphCat.isoEquiv`: isomorphisms in the category are isomorphisms of graphs.
* `LoopGraphCat.isTerminalLoop`: the loop graph `K₁°` is terminal; `LoopGraphCat.isInitialEmpty`:
  the graph without vertices is initial.
* `LoopGraphCat.isLimitProd`: **the direct product `LoopGraph.prod`, with its two projections, is
  the categorical product**. Hence the category has all finite products.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Example 4.11, p. 62;
  Definition 4.23 and Proposition 4.24, p. 66.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TopComb

/-- The category of graphs with loops allowed, with graph homomorphisms as morphisms. -/
structure LoopGraphCat : Type (u + 1) where
  /-- The bundled graph on a vertex type. -/
  of ::
  /-- The type of vertices. -/
  carrier : Type u
  /-- The graph. -/
  graph : LoopGraph carrier

namespace LoopGraphCat

instance : Category LoopGraphCat.{u} where
  Hom X Y := X.graph.Hom Y.graph
  id X := RelHom.id X.graph.Adj
  comp f g := RelHom.comp g f

variable {X Y : LoopGraphCat.{u}}

/-- A graph homomorphism as a morphism of the category. -/
def ofHom {V W : Type u} {G : LoopGraph V} {H : LoopGraph W} (f : G.Hom H) : of V G ⟶ of W H := f

/-- The graph homomorphism underlying a morphism. -/
def hom (f : X ⟶ Y) : X.graph.Hom Y.graph := f

@[simp] theorem hom_id : hom (𝟙 X) = RelHom.id X.graph.Adj := rfl

@[simp] theorem hom_comp {Z : LoopGraphCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    hom (f ≫ g) = (hom g).comp (hom f) := rfl

@[simp] theorem hom_ofHom {V W : Type u} {G : LoopGraph V} {H : LoopGraph W} (f : G.Hom H) :
    hom (ofHom f) = f := rfl

/-- Two morphisms that agree on the vertices are equal. -/
@[ext] theorem hom_ext {f g : X ⟶ Y} (h : ∀ v, hom f v = hom g v) : f = g := RelHom.ext h

theorem hom_inv_hom_apply (e : X ≅ Y) (v : X.carrier) : hom e.inv (hom e.hom v) = v :=
  DFunLike.congr_fun (congrArg hom e.hom_inv_id) v

theorem hom_hom_inv_apply (e : X ≅ Y) (v : Y.carrier) : hom e.hom (hom e.inv v) = v :=
  DFunLike.congr_fun (congrArg hom e.inv_hom_id) v

/-- The isomorphisms of the category are the isomorphisms of graphs. -/
def isoEquiv : (X ≅ Y) ≃ X.graph.Iso Y.graph where
  toFun e :=
    { toFun := hom e.hom
      invFun := hom e.inv
      left_inv := hom_inv_hom_apply e
      right_inv := hom_hom_inv_apply e
      map_rel_iff' := fun {a b} => by
        refine ⟨fun h => ?_, fun h => (hom e.hom).map_rel h⟩
        have h' : X.graph.Adj (hom e.inv (hom e.hom a)) (hom e.inv (hom e.hom b)) :=
          (hom e.inv).map_rel h
        rwa [hom_inv_hom_apply, hom_inv_hom_apply] at h' }
  invFun e :=
    { hom := e.toRelEmbedding.toRelHom
      inv := e.symm.toRelEmbedding.toRelHom
      hom_inv_id := hom_ext fun v => e.symm_apply_apply v
      inv_hom_id := hom_ext fun v => e.apply_symm_apply v }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two graphs are isomorphic in the category if and only if they are isomorphic as graphs. -/
theorem nonempty_iso_iff : Nonempty (X ≅ Y) ↔ Nonempty (X.graph.Iso Y.graph) :=
  isoEquiv.nonempty_congr

/-! ### Terminal and initial objects -/

/-- The loop graph `K₁°` with its vertex in any universe. -/
def loopObj : LoopGraphCat.{u} := of PUnit ⊤

/-- The loop graph `K₁°` is a terminal object. -/
def isTerminalLoop : IsTerminal loopObj.{u} :=
  IsTerminal.ofUniqueHom (fun _ => ⟨fun _ => PUnit.unit, fun _ => trivial⟩)
    fun _ _ => hom_ext fun _ => rfl

/-- The graph without vertices. -/
def emptyObj : LoopGraphCat.{u} := of PEmpty ⊥

/-- The graph without vertices is an initial object. -/
def isInitialEmpty : IsInitial emptyObj.{u} :=
  IsInitial.ofUniqueHom (fun _ => ⟨fun v => v.elim, fun {a} => a.elim⟩)
    fun _ _ => hom_ext fun v => v.elim

/-! ### Products -/

/-- The direct product of two graphs, with its projections. -/
def prodFan (X Y : LoopGraphCat.{u}) : BinaryFan X Y :=
  BinaryFan.mk (P := of (X.carrier × Y.carrier) (X.graph.prod Y.graph))
    (prodRel.fst X.graph.Adj Y.graph.Adj) (prodRel.snd X.graph.Adj Y.graph.Adj)

/-- **The direct product of two graphs is their categorical product.** -/
def isLimitProd (X Y : LoopGraphCat.{u}) : IsLimit (prodFan X Y) :=
  BinaryFan.isLimitMk (fun s => prodRel.lift (hom s.fst) (hom s.snd)) (fun _ => rfl)
    (fun _ => rfl) fun _ _ h₁ h₂ => prodRel.hom_ext h₁ h₂

instance : HasTerminal LoopGraphCat.{u} := isTerminalLoop.hasTerminal

instance : HasInitial LoopGraphCat.{u} := isInitialEmpty.hasInitial

instance : HasBinaryProducts LoopGraphCat.{u} :=
  have (X Y : LoopGraphCat.{u}) : HasLimit (pair X Y) := ⟨⟨⟨_, isLimitProd X Y⟩⟩⟩
  hasBinaryProducts_of_hasLimit_pair _

instance : HasFiniteProducts LoopGraphCat.{u} :=
  hasFiniteProducts_of_has_binary_and_terminal

end LoopGraphCat

end TopComb
