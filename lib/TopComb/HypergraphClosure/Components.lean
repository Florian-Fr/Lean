module

public import TopComb.HypergraphClosure.Subdivision
public import TopComb.Simplicial.VertexComponents
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

/-!
# Components of the restricted barycentric subdivision

Proposition 16 of arXiv:2409.18310v2. Each component contains a maximal edge.
If no edge is shared by two distinct maximal edges, the assignment of the
unique maximal edge is constant on components.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Persistence TopComb.VertexComponents
open TauCeti.AbstractSimplicialComplex
open scoped Classical

namespace TopComb.HypergraphClosure

/-- The rank of ordinary simplicial homology in degree zero counts edge components. -/
theorem finrank_zero (R : Type) [CommRing R] [Nontrivial R] (K : Simp) :
    Module.finrank R ((homology R 0).obj K) = Nat.card (Components (onVertices K.faces)) := by
  let L := onVertices K.faces
  let e := realizationEquiv L
  have : Finite (Components L) := Finite.of_surjective (ofVertex L)
    (by
      intro x
      induction x using Quot.ind with
      | _ v => exact ⟨v,rfl⟩)
  have : Finite (ZerothHomotopy L.Realization) := Finite.of_equiv _ e
  let : Fintype (ZerothHomotopy L.Realization) := Fintype.ofFinite _
  let : LinearOrder (vertexSet K.faces) := IsWellOrder.linearOrder WellOrderingRel
  let i := (TauCeti.orderedSimplicialHomologyIsoSingularHomology L R 0 ≪≫
    (TopCat.of L.Realization).singularHomology₀Iso (ModuleCat.of R R) ≪≫
      ModuleCat.coprodIsoDirectSum _).toLinearEquiv
  change Module.finrank R ((TauCeti.orderedSimplicialChainComplex L R).homology 0) = _
  rw [i.finrank_eq, Nat.card_congr e, Nat.card_eq_fintype_card]
  change Module.finrank R (DirectSum (ZerothHomotopy L.Realization) fun _ => R) = _
  simp [Module.finrank_directSum]

namespace Hyp

variable (H : Hyp)

/-- The toplexes are the maximal elements of the edge containment poset. -/
abbrev Toplex := {e : H.edges // IsMax e}

/-- No edge belongs to the intersection of two distinct toplexes. -/
def Separate : Prop :=
  ∀ (e : H.edges) (a b : H.Toplex), e ≤ a.val → e ≤ b.val → a = b

theorem exists_toplex (e : H.edges) : ∃ a : H.Toplex, e ≤ a.val := by
  obtain ⟨a,ha,h⟩ := Finite.exists_le_maximal (p := fun _ : H.edges => True) (a := e) trivial
  exact ⟨⟨a,fun _ h' => h.2 trivial h'⟩,ha⟩

/-- Equality of edges for the order complex on the edge set. -/
local instance edgeDecidableEq : DecidableEq H.edges := Classical.typeDecidableEq _

/-- The order complex on the vertices used to compute simplicial homology. -/
abbrev nesting := onVertices (orderComplex H.edges).toPreAbstractSimplicialComplex

/-- Every edge occurs as a vertex of the order complex. -/
def asVertex (e : H.edges) : vertexSet (orderComplex H.edges).toPreAbstractSimplicialComplex :=
  ⟨e,(orderComplex H.edges).singleton_mem e⟩

theorem comparable_iff (e d : vertexSet (orderComplex H.edges).toPreAbstractSimplicialComplex) :
    {e,d} ∈ H.nesting ↔ e.val ≤ d.val ∨ d.val ≤ e.val := by
  rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_onVertices, Finset.image_insert, Finset.image_singleton,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, pair_mem_orderComplex_iff]

/-- The component of a toplex in the order complex. -/
def toplexComponent (a : H.Toplex) : Components H.nesting :=
  ofVertex H.nesting (H.asVertex a.val)

theorem toplexComponent_surjective : Function.Surjective H.toplexComponent := by
  intro c
  induction c using Quot.ind with
  | _ e =>
    obtain ⟨a,ha⟩ := H.exists_toplex e.val
    exact ⟨a, Quot.sound ((H.comparable_iff _ _).mpr (.inr ha))⟩

theorem toplexComponent_injective (h : H.Separate) : Function.Injective H.toplexComponent := by
  choose t ht using H.exists_toplex
  have he (e d : H.edges) (h' : e ≤ d) : t e = t d :=
    h e _ _ (ht e) (h'.trans (ht d))
  let g : Components H.nesting → H.Toplex :=
    Quot.lift (fun e => t e.val) (by
      intro e d hed
      rcases (H.comparable_iff e d).mp hed with ed | de
      · exact he _ _ ed
      · exact (he _ _ de).symm)
  have hi : Function.LeftInverse g H.toplexComponent :=
    fun a => h a.val (t a.val) a (ht a.val) le_rfl
  exact hi.injective

/-- **Proposition 16.** The zeroth Betti number of the restricted subdivision is
at most the number of toplexes. -/
theorem res_betti_zero_le (R : Type) [CommRing R] [Nontrivial R]
    (h : ∀ e ∈ H.edges, e.Nonempty) :
    Module.finrank R (H.resHomology R 0) ≤ Nat.card H.Toplex := by
  rw [resHomology, ← H.edgeOrder_eq_restricted h, finrank_zero]
  exact Nat.card_le_card_of_surjective _ H.toplexComponent_surjective

/-- **Proposition 16, equality.** Under the separation hypothesis the toplexes
index the components bijectively. -/
theorem res_betti_zero_eq (R : Type) [CommRing R] [Nontrivial R]
    (h : ∀ e ∈ H.edges, e.Nonempty) (hs : H.Separate) :
    Module.finrank R (H.resHomology R 0) = Nat.card H.Toplex := by
  rw [resHomology, ← H.edgeOrder_eq_restricted h, finrank_zero]
  exact (Nat.card_congr (Equiv.ofBijective _
    ⟨H.toplexComponent_injective hs,H.toplexComponent_surjective⟩)).symm

end Hyp
end TopComb.HypergraphClosure
