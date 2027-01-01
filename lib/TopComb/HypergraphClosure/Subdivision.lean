module

public import TopComb.HypergraphClosure.Homology
public import TopComb.Nerve.MappingCylinder
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Restricted and relative subdivisions of hypergraphs

Definitions 5, 11, 12, 14, 18 and 19 and Propositions 13 and 17 of arXiv:2409.18310v2.
The ambient vertices of the subdivision are finite sets. Restriction to the edges
retains precisely the chains of nonempty edges. Taking the order complex of all
edges also allows the empty edge as a vertex.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Persistence TauCeti.AbstractSimplicialComplex
open scoped Classical

namespace TopComb.HypergraphClosure

/-- The objects in Definition 5. A subset can occur as an edge at most once. -/
structure Hyp where
  /-- Ambient vertex set. -/
  V : Type
  /-- Family of edges. -/
  edges : Set (Finset V)
  [finiteV : Finite V]

attribute [instance] Hyp.finiteV

/-- The morphisms in Definition 5. -/
abbrev Hyp.Arrow (H K : Hyp) :=
  {f : H.V → K.V // ∀ e ∈ H.edges, e.image f ∈ K.edges}

instance : Category Hyp where
  Hom := Hyp.Arrow
  id H := ⟨id, fun e he => by simpa using he⟩
  comp f g := ⟨g.val ∘ f.val, fun e he => by
    rw [← Finset.image_image]
    exact g.property _ (f.property e he)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace Hyp

variable (H : Hyp)

/-- Give each edge its own set of vertices as label. -/
def multi : MHyp := ⟨H.V, H.edges, fun e => e.val⟩

/-- Faces of the upper closure on the given ambient set. -/
def upperFaces : Set (Finset H.V) := H.multi.upper.faces.faces

/-- Definition 11, the order complex on the faces of the upper closure. -/
def subdivision : PreAbstractSimplicialComplex (Finset H.V) :=
  Nerve.fullSub (orderComplex (Finset H.V)).toPreAbstractSimplicialComplex
    H.upperFaces

/-- Definition 12, the induced subcomplex on edges. -/
def restricted : Simp := ⟨H.edges, H.subdivision.restrict H.edges⟩

/-- Order complex of the containment poset of all edges. -/
def edgeOrder : Simp := ⟨H.edges, (orderComplex H.edges).toPreAbstractSimplicialComplex⟩

theorem mem_restricted (σ : Finset H.edges) :
    σ ∈ H.restricted.faces ↔ σ ∈ orderComplex H.edges ∧ ∀ e ∈ σ, e.val.Nonempty := by
  change σ ∈ H.subdivision.restrict H.edges ↔ _
  rw [PreAbstractSimplicialComplex.mem_restrict_iff, subdivision, Nerve.mem_fullSub,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff',
    mem_orderComplex_iff', Finset.image_nonempty]
  constructor
  · rintro ⟨⟨hn,hc⟩,hu⟩
    refine ⟨⟨hn,fun e he d hd => hc _ (Finset.mem_image_of_mem _ he) _
      (Finset.mem_image_of_mem _ hd)⟩, fun e he => ?_⟩
    exact (MHyp.mem_upper (H := H.multi) (σ := e.val) |>.mp
      (hu (Finset.mem_image_of_mem _ he))).1
  · rintro ⟨⟨hn,hc⟩,hu⟩
    refine ⟨⟨hn,?_⟩,?_⟩
    · intro e he d hd
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hd
      exact hc x hx y hy
    · intro e he
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
      exact (MHyp.mem_upper (H := H.multi) (σ := x.val)).mpr
        ⟨hu x hx,x,fun _ h => h⟩

/-- **Proposition 13.** When all edges are nonempty the constructions agree. -/
theorem edgeOrder_eq_restricted (h : ∀ e ∈ H.edges, e.Nonempty) :
    H.edgeOrder = H.restricted := by
  apply congrArg (fun K => Simp.mk H.edges K)
  apply PreAbstractSimplicialComplex.ext
  ext σ
  exact (H.mem_restricted σ).trans
    (and_iff_left (fun e _ => h _ e.property)) |>.symm

/-- Definition 14, restricted barycentric subdivision homology. -/
def resHomology (R : Type) [Ring R] (p : ℕ) : ModuleCat R :=
  (homology R p).obj H.restricted

/-- Definition 18, the induced subcomplex on the absent edges. -/
def missing : PreAbstractSimplicialComplex (Finset H.V) :=
  Nerve.fullSub H.subdivision H.edgesᶜ

theorem missing_le : H.missing ≤ H.subdivision :=
  Nerve.fullSub_le _ _

/-- Restrict an ambient well-order to the vertices, with the inherited
decidable equality used by the simplicial maps. -/
abbrev vertexOrder {X : Type} (K : PreAbstractSimplicialComplex X) :
    LinearOrder (vertexSet K) :=
  letI o : LinearOrder (vertexSet K) :=
    @LinearOrder.lift' _ _ (linearOrderOfSTO WellOrderingRel) Subtype.val Subtype.val_injective
  { o with
    toDecidableEq := fun a b => Subtype.instDecidableEq a b
    compare_eq_compareOfLessAndEq := fun a b => by
      rw [o.compare_eq_compareOfLessAndEq]
      congr }

/-- Homology of the quotient of ordered simplicial chains by a subcomplex. -/
def relative {X : Type} {L K : PreAbstractSimplicialComplex X}
    (hLK : L ≤ K) (R : Type) [Ring R] (p : ℕ) : ModuleCat R :=
  letI := vertexOrder L
  letI := vertexOrder K
  let i := onVerticesMap (K := L) (L := K) id
    (fun _ h => by rw [Finset.image_id]; exact hLK h)
  (Limits.cokernel (TauCeti.orderedSimplicialChainComplexMap R i)).homology p

/-- Definition 19. The relative chains are the cokernel of the inclusion of
the ordered simplicial chains on the missing subcomplex. -/
def relHomology (R : Type) [Ring R] (p : ℕ) : ModuleCat R :=
  relative H.missing_le R p

/-- The order-preserving function on edges induced by the vertex map. -/
def mapEdges {H K : Hyp} (f : H.Arrow K) : H.edges →o K.edges :=
  ⟨fun e => ⟨e.val.image f.val, f.property _ e.property⟩,
    fun _ _ h => Finset.image_subset_image h⟩

end Hyp

/-- **Proposition 17.** The order complex construction is functorial,
including for hypergraphs with an empty edge. -/
def edgeOrderFunctor : Hyp ⥤ Simp where
  obj H := H.edgeOrder
  map {H K} f := ⟨Hyp.mapEdges f, fun _ h => by
    let : DecidableEq K.edges := Classical.typeDecidableEq _
    have h' := (orderComplexMap (Hyp.mapEdges f)).map_face h
    rw [coe_orderComplexMap] at h'
    exact h'⟩
  map_id H := by
    apply Subtype.ext
    funext e
    apply Subtype.ext
    exact Finset.image_id
  map_comp f g := by
    apply Subtype.ext
    funext e
    apply Subtype.ext
    symm
    exact Finset.image_image

/-- Definition 14 on the order complex, with its maps on homology. -/
def edgeOrderHomology (R : Type) [Ring R] (p : ℕ) : Hyp ⥤ ModuleCat R :=
  edgeOrderFunctor ⋙ homology R p

theorem edgeOrderHomology_eq (R : Type) [Ring R] (p : ℕ) (H : Hyp)
    (h : ∀ e ∈ H.edges, e.Nonempty) :
    (edgeOrderHomology R p).obj H = H.resHomology R p :=
  congrArg (homology R p).obj (H.edgeOrder_eq_restricted h)

end TopComb.HypergraphClosure
