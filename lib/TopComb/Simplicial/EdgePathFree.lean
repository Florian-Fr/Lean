module

public import TopComb.Simplicial.EdgePathPresentation
public import TopComb.Simplicial.VertexComponents
public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# Free fundamental groups of simplicial complexes

* `isFreeGroup_edgePathGroup_of_card_le_two`: the edge-path group of a graph, that is, of an
  abstract simplicial complex whose faces have at most two vertices, is free.
* `nonempty_edgePathGroupEquiv_of_retract`: let `Z` be a subcomplex of `K` with the same
  vertices, and let `q` assign to each edge of `K` a class of paths in `Z` with the same ends such
  that `q` respects the triangles of `K`, is the identity on the edges of `Z`, and is homotopic to
  the edge in `K`.
  Then `K` and `Z` have isomorphic edge-path groups.
* `isFreeGroup_fundamentalGroup_realization`: if `K` has finitely many vertices and its edge-path
  groups at all vertices are free, then the fundamental group of the realization is free at every
  base point.
-/

@[expose] public section

universe u

namespace TopComb

open AbstractSimplicialComplex

/-- A group presented without relators is free. -/
theorem isFreeGroup_presentedGroup_of_eq_empty {α : Type*} {rels : Set (FreeGroup α)}
    (h : rels = ∅) : IsFreeGroup (PresentedGroup rels) := by
  subst h
  have he : Subgroup.normalClosure (∅ : Set (FreeGroup α)) = ⊥ :=
    Subgroup.normalClosure_empty
  exact IsFreeGroup.ofMulEquiv
    ((QuotientGroup.quotientMulEquivOfEq he).trans QuotientGroup.quotientBot).symm

/-- The edge-path group of a graph is free. -/
theorem isFreeGroup_edgePathGroup_of_card_le_two {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (hK : ∀ s ∈ K, s.card ≤ 2) (v₀ : ι) :
    IsFreeGroup (K.EdgePathGroup v₀) := by
  have hr : edgeRels K v₀ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro r ⟨a, b, c, hab, hbc, ht, -, -⟩
    obtain ⟨σ, hσ, ha, hb, hc⟩ := K.isTriangle_iff.1 ht
    have h3 : ({a, b, c} : Finset ι).card = 3 :=
      Finset.card_eq_three.2 ⟨a, b, c, hab.ne, (hab.trans hbc).ne, hbc.ne, rfl⟩
    have hsub : ({a, b, c} : Finset ι) ⊆ σ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    have := hK σ hσ
    omega
  have := isFreeGroup_presentedGroup_of_eq_empty hr
  exact IsFreeGroup.ofMulEquiv (edgePresentationEquiv K v₀)

section Retract

variable {ι : Type u} {K Z : AbstractSimplicialComplex ι}

/-- The path class in `Z` obtained by replacing every edge of a path in `K`. -/
def replaceEdges (q : ∀ {a b : ι}, K.IsEdge a b → Z.EdgePathClass a b) :
    ∀ {a b : ι}, K.EdgePath a b → Z.EdgePathClass a b
  | _, _, .nil => EdgePathClass.id _
  | _, _, .cons h p => EdgePathClass.comp (q h) (replaceEdges q p)

variable (q : ∀ {a b : ι}, K.IsEdge a b → Z.EdgePathClass a b)

theorem replaceEdges_append {a b c : ι} (p : K.EdgePath a b) (p' : K.EdgePath b c) :
    replaceEdges q (p.append p') =
      EdgePathClass.comp (replaceEdges q p) (replaceEdges q p') := by
  induction p with
  | nil => simp [EdgePath.nil_append, replaceEdges]
  | cons h p ih => simp [EdgePath.cons_append, replaceEdges, ih, EdgePathClass.comp_assoc]

variable (hq : ∀ {a b c : ι} (h : K.IsTriangle a b c),
  EdgePathClass.comp (q h.isEdge₁₂) (q h.isEdge₂₃) = q h.isEdge₁₃)
include hq

theorem replaceEdge_self (a : ι) (h : K.IsEdge a a) : q h = EdgePathClass.id a := by
  have h1 := congrArg (EdgePathClass.comp (EdgePathClass.inv (q h)))
    (hq (a := a) (b := a) (c := a) h.isTriangle_left)
  rwa [← EdgePathClass.comp_assoc, EdgePathClass.inv_comp, EdgePathClass.id_comp] at h1

theorem replaceEdges_homotopic {a b : ι} {p p' : K.EdgePath a b} (h : K.EdgePathHomotopic p p') :
    replaceEdges q p = replaceEdges q p' := by
  have hstep : ∀ {a b : ι} {p p' : K.EdgePath a b}, K.EdgePathStep p p' →
      replaceEdges q p = replaceEdges q p' := by
    intro a b p p' h
    cases h with
    | loop_del p ha p' =>
      rw [replaceEdges_append, replaceEdges_append, replaceEdges, replaceEdge_self q hq,
        EdgePathClass.id_comp]
    | loop_ins p ha p' =>
      rw [replaceEdges_append, replaceEdges_append, replaceEdges, replaceEdge_self q hq,
        EdgePathClass.id_comp]
    | triangle_contract p hab hbc hac ht p' =>
      rw [replaceEdges_append, replaceEdges_append, replaceEdges, replaceEdges, replaceEdges,
        ← hq ht, EdgePathClass.comp_assoc]
    | triangle_expand p hab hbc hac ht p' =>
      rw [replaceEdges_append, replaceEdges_append, replaceEdges, replaceEdges, replaceEdges,
        ← hq ht, EdgePathClass.comp_assoc]
  rw [edgePathHomotopic_iff] at h
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (hstep hs)

variable (hZ : IsSimplicialVertexMap Z K id)
  (hqZ : ∀ {a b : ι} (h : Z.IsEdge a b), q (hZ.isEdge h) = EdgePathClass.ofEdge h)
  (hqK : ∀ {a b : ι} (h : K.IsEdge a b), hZ.edgePathClass (q h) = EdgePathClass.ofEdge h)
include hqZ hqK

/-- **Replacing edges by paths in a subcomplex.** Let `Z` be a subcomplex of `K` and let `q`
assign to each edge of `K` a class of paths in `Z` with the same ends, compatible with the
triangles of `K`, equal to the edge for the edges of `Z`, and homotopic to the edge in `K`. Then
the edge-path groups of `Z` and `K` are isomorphic. -/
theorem nonempty_edgePathGroupEquiv_of_retract (v₀ : ι) :
    Nonempty (Z.EdgePathGroup v₀ ≃* K.EdgePathGroup v₀) := by
  refine ⟨MulEquiv.ofBijective (hZ.edgePathGroupHom v₀) ⟨?_, ?_⟩⟩
  · let r : K.EdgePathClass v₀ v₀ → Z.EdgePathClass v₀ v₀ :=
      EdgePathClass.lift (replaceEdges q) fun _ _ h => replaceEdges_homotopic q hq h
    refine Function.LeftInverse.injective (g := r) fun x => ?_
    induction x using EdgePathClass.ind with
    | hmk p =>
      have key : ∀ {a b : ι} (p : Z.EdgePath a b),
          replaceEdges q (hZ.edgePath p) = EdgePathClass.mk p := by
        intro a b p
        induction p with
        | nil =>
          rw [IsSimplicialVertexMap.edgePath_nil, replaceEdges]
          exact EdgePathClass.id_def _
        | cons h p ih =>
          rw [EdgePathClass.mk_cons, ← ih, ← hqZ h]
          rfl
      rw [IsSimplicialVertexMap.edgePathGroupHom_apply, IsSimplicialVertexMap.edgePathClass_mk]
      exact (EdgePathClass.lift_mk _ _ _).trans (key p)
  · intro x
    induction x using EdgePathClass.ind with
    | hmk p =>
      have key : ∀ {a b : ι} (p : K.EdgePath a b),
          hZ.edgePathClass (replaceEdges q p) = EdgePathClass.mk p := by
        intro a b p
        induction p with
        | nil =>
          rw [replaceEdges, EdgePathClass.id_def, IsSimplicialVertexMap.edgePathClass_mk]
          rfl
        | cons h p ih =>
          rw [EdgePathClass.mk_cons, ← ih, ← hqK h, replaceEdges]
          exact hZ.edgePathClass_comp _ _
      exact ⟨replaceEdges q p, key p⟩

end Retract

/-- If all edge-path groups of a complex on finitely many vertices are free, then the fundamental
group of its realization is free at every base point. -/
theorem isFreeGroup_fundamentalGroup_realization {ι : Type u} [Finite ι]
    (K : AbstractSimplicialComplex ι) (h : ∀ v, IsFreeGroup (K.EdgePathGroup v))
    (x : K.Realization) : IsFreeGroup (FundamentalGroup K.Realization x) := by
  classical
  let v := VertexComponents.supportVertex K x
  have := h v
  obtain ⟨γ⟩ := VertexComponents.joined_vertex K (VertexComponents.mem_star K x)
  exact IsFreeGroup.ofMulEquiv ((K.edgePathGroupMulEquivFundamentalGroup v).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm))

/-- Freeness of the fundamental group at every base point is invariant under homotopy
equivalence. -/
theorem isFreeGroup_fundamentalGroup_of_homotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    (h : ∀ y, IsFreeGroup (FundamentalGroup Y y)) (x : X) : IsFreeGroup (FundamentalGroup X x) :=
  have := h (e.toFun x)
  IsFreeGroup.ofMulEquiv (e.fundamentalGroupMulEquiv x).symm

end TopComb
