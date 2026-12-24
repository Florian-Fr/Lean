module

public import TopComb.Hom.EdgeNeighborhood

/-!
# Chapter 18, Section 2: the neighbourhood complex and `Hom(K₂, G)`

D. N. Kozlov, *Combinatorial Algebraic Topology*, Theorem 18.3, p. 313.

Graphs are finite and may have loops. `Bip(G)` has the poset of cells `bipCells G.Adj`, the pairs
`(A, B)` of nonempty sets of vertices with `A × B ⊆ E(G)`, and its barycentric subdivision
`Bd Bip(G)` is the order complex of this poset. The neighbourhood complex `N(G)` is
`relNeighborhoodPre G.Adj`: its simplices are the nonempty sets of vertices with a common neighbour.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open TopComb TopComb.Nerve
open scoped ContinuousMap

namespace CombinatorialAlgebraicTopology

variable {V : Type*} [Finite V]

/-- **Theorem 18.3** (p. 313). For every finite graph `G`, the neighbourhood complex `N(G)` and the
complex `Bip(G)`, or rather its barycentric subdivision, have the same simple homotopy type. -/
theorem theorem_18_3 (G : LoopGraph V) :
    SameSimpleHomotopyType (relNeighborhoodPre G.Adj)
      (orderComplex (bipCells G.Adj)).toPreAbstractSimplicialComplex :=
  (sameSimpleHomotopyType_bipCells G.Adj).symm

/-- **Theorem 18.3** (p. 313) for `Hom(K₂, G)`, which is isomorphic to `Bip(G)`: the neighbourhood
complex and the barycentric subdivision of `Hom(K₂, G)` have the same simple homotopy type. -/
theorem theorem_18_3_hom (G : LoopGraph V) :
    SameSimpleHomotopyType (relNeighborhoodPre G.Adj)
      (orderComplex (HomCell (LoopGraph.complete 2).Adj G.Adj)).toPreAbstractSimplicialComplex :=
  (HomCell.sameSimpleHomotopyType_edge G.Adj).symm

/-- **Theorem 18.3** (p. 313): a homotopy equivalence. The projection `(A, B) ↦ A` induces a
homotopy equivalence from `Bd Bip(G)` to the barycentric subdivision of `N(G)`. -/
theorem theorem_18_3_projection [DecidableEq V] (G : LoopGraph V) :
    ∃ E : (orderComplex (bipCells G.Adj)).Realization ≃ₕ
        (orderComplex (Face (relNeighborhoodPre G.Adj))).Realization,
      E.toFun = (orderComplexMap (bipFst G.Adj)).realizationMap :=
  exists_homotopyEquiv_bipFst G.Adj

end CombinatorialAlgebraicTopology
