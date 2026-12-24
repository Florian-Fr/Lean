module

public import TopComb.Hom.Neighborhood
public import TopComb.Nerve.SimpleFiber
public import TopComb.Nerve.UpperFiber
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence

/-!
# Complete bipartite subgraphs and the neighbourhood complex: simple homotopy type

For a relation `s` between finite sets `V` and `W`, the complex `Bip(s)` of complete bipartite
subgraphs has the simple homotopy type of the neighbourhood complex `N(s)`. For a graph `G` this
compares `Hom(K₂, G) ≅ Bip(G)` with `N(G)`. The comparison map is the projection `(A, B) ↦ A`. Its
fiber `{(A', B) | A ⊆ A'}` over a face `A` collapses by the descending closure operator
`(A', B) ↦ (A, B)` to a cone, whose apex is `(A, N(A))` for the set `N(A)` of all common neighbours.

* `collapsible_bipFst_fiber`: the fibers are collapsible.
* `sameSimpleHomotopyType_bipCells`: the simple homotopy type.
* `exists_homotopyEquiv_bipFst`: the projection is a homotopy equivalence from the order complex of
  `Bip(s)` to that of the face poset of the neighbourhood complex.
* `HomCell.sameSimpleHomotopyType_edge`: the statement for `Hom(K₂, s)` and symmetric `s`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 18.3, p. 313. The proof
  here uses a fiber lemma in place of the crosscut complex.
-/

@[expose] public section

open Finset AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open scoped ContinuousMap

namespace TopComb

open Nerve ProductComplex

variable {V W : Type*}

/-- For finite `V` and `W`, the fibers `{(A', B) | A ⊆ A'}` of the projection `(A', B) ↦ A'` of the
complex of complete bipartite subgraphs to the neighbourhood complex are collapsible. -/
theorem collapsible_bipFst_fiber [Finite V] [Finite W] (s : V → W → Prop)
    (A : Face (relNeighborhoodPre s)) :
    Collapsible
      (orderComplex {p : bipCells s // A ≤ bipFst s p}).toPreAbstractSimplicialComplex := by
  classical
  -- the cells `(A, B)`
  let c (B : NonemptyFinset W) (hB : ∀ a ∈ A.1, ∀ b ∈ B.1, s a b) :
      {p : bipCells s // A ≤ bipFst s p} := ⟨⟨(⟨A.1, A.2.1⟩, B), hB⟩, le_rfl⟩
  let φ : {p : bipCells s // A ≤ bipFst s p} →o {p : bipCells s // A ≤ bipFst s p} :=
    { toFun := fun p => c p.1.1.2 fun a ha => p.1.2 a (p.2 ha)
      monotone' := fun _ _ h => ⟨le_rfl, h.2⟩ }
  -- the maximal one, for the set of all common neighbours of `A`
  let N : NonemptyFinset W := ⟨(Set.toFinite {w | ∀ a ∈ A.1, s a w}).toFinset, by
    obtain ⟨w, hw⟩ := A.2.2
    exact ⟨w, (Set.Finite.mem_toFinset _).2 hw⟩⟩
  have hN : ∀ a ∈ A.1, ∀ b ∈ N.1, s a b := fun a ha b hb => (Set.Finite.mem_toFinset _).1 hb a ha
  refine Collapsible.of_collapsesTo (collapsesTo_range_of_descending φ (fun _ => rfl)
    fun p => ⟨p.2, le_rfl⟩) ?_
  refine collapsible_fullSub_of_comparable (Set.toFinite _) (c := c N hN) ⟨c N hN, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  exact Or.inl ⟨le_rfl, fun b hb => (Set.Finite.mem_toFinset _).2 fun a ha => p.1.2 a (p.2 ha) b hb⟩

/-- **`Bip(s)` and the neighbourhood complex have the same simple homotopy type.** Here `Bip(s)` is
represented by its barycentric subdivision, the order complex of its poset of cells. The relation
`s` is arbitrary; for a graph, loops are allowed. -/
theorem sameSimpleHomotopyType_bipCells [Finite V] [Finite W] (s : V → W → Prop) :
    SameSimpleHomotopyType (orderComplex (bipCells s)).toPreAbstractSimplicialComplex
      (relNeighborhoodPre s) := by
  classical
  exact (sameSimpleHomotopyType_of_collapsible_fiber_ge (bipFst s)
    (collapsible_bipFst_fiber s)).trans
      (sameSimpleHomotopyType_barycentricSubdivision (Set.toFinite _)).symm

/-- The projection `(A, B) ↦ A` is a homotopy equivalence from the order complex of the poset of
cells of `Bip(s)` to the order complex of the face poset of the neighbourhood complex. -/
theorem exists_homotopyEquiv_bipFst [Finite V] [Finite W] [DecidableEq V] [DecidableEq W]
    (s : V → W → Prop) :
    ∃ e : (orderComplex (bipCells s)).Realization ≃ₕ
        (orderComplex (Face (relNeighborhoodPre s))).Realization,
      e.toFun = (orderComplexMap (bipFst s)).realizationMap := by
  refine exists_homotopyEquiv_orderComplexMap_of_ge (bipFst s) fun A => ?_
  exact (collapsible_bipFst_fiber s A).contractibleSpace_realization

/-- For a symmetric relation `s` on a finite set, `Hom(K₂, s)` and the neighbourhood complex of `s`
have the same simple homotopy type. -/
theorem HomCell.sameSimpleHomotopyType_edge [Finite W] (s : W → W → Prop) [Std.Symm s] :
    SameSimpleHomotopyType
      (orderComplex (HomCell (⊤ : SimpleGraph (Fin 2)).Adj s)).toPreAbstractSimplicialComplex
      (relNeighborhoodPre s) :=
  (sameSimpleHomotopyType_orderComplex_of_orderIso (HomCell.edgeIso s)).trans
    (sameSimpleHomotopyType_bipCells s)

end TopComb
