module

public import TopComb.Hom.Flag

/-!
# Chapter 18, Section 1: morphism complexes and the prodsimplicial flag construction

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 18.1.1, pp. 309–310.

The complex `Hom_M(A, B)` of a set `M` of maps `A → B` is `morphismComplex M`; its `1`-skeleton is
the graph `(morphismComplex M).skeleton` on the vertices of the complex. The finite set of the
vertices of a cell `η` is `(morphismComplex M).cellVertices η`. The poset of cells of the
prodsimplicial flag complex `PF(Γ)` of a graph `Γ` is `ProductFlagCell Γ`, where a cell is given by
its set of vertices. The set `A` is finite. For a graph `T` without loops, `Hom(T, G)` is the
complex `Hom_M` for the set `M` of the homomorphisms from `T` to `G`.
-/

@[expose] public section

open Finset TopComb TopComb.ProductComplex

namespace CombinatorialAlgebraicTopology

variable {A B A' B' : Type*}

/-- **Proposition 18.1** (p. 309), second statement. The complexes `Hom_M(A, B)` are prodsimplicial
flag complexes: `Hom_M` is isomorphic to `PF` of its `1`-skeleton, and a cell corresponds to the set
of its vertices. -/
theorem proposition_18_1 [Finite A] (M : Set (A → B)) :
    ∃ F : morphismComplex M ≃o ProductFlagCell (morphismComplex M).skeleton,
      ∀ η, (F η).1 = (morphismComplex M).cellVertices η :=
  ⟨morphismComplexIso M, fun _ => rfl⟩

/-- **Proposition 18.1** (p. 309), first statement. An isomorphism `e` between the `1`-skeletons of
two complexes `Hom_M(A, B)` and `Hom_{M'}(A', B')` extends to an isomorphism of polyhedral
complexes: there is an isomorphism of the posets of cells that is given on the sets of vertices of
the cells by `e`, and that preserves the dimension of the cells. -/
theorem proposition_18_1_iso [Fintype A] [Fintype A'] {M : Set (A → B)} {M' : Set (A' → B')}
    (e : (morphismComplex M).skeleton ≃g (morphismComplex M').skeleton) :
    ∃ F : morphismComplex M ≃o morphismComplex M',
      (∀ η, (morphismComplex M').cellVertices (F η) =
        ((morphismComplex M).cellVertices η).map e.toEquiv.toEmbedding) ∧
      ∀ η, dim (F η).1 = dim η.1 :=
  ⟨morphismComplexCongr e, cellVertices_morphismComplexCongr e, dim_orderIso _⟩

/-- **Proposition 18.1** (p. 309) for complexes of graph homomorphisms. If `T` and `T'` are finite
graphs without loops and the `1`-skeletons of `Hom(T, G)` and `Hom(T', G')` are isomorphic, then the
complexes are isomorphic. -/
theorem proposition_18_1_hom [Finite A] [Finite A'] {T : LoopGraph A} {T' : LoopGraph A'}
    (hT : T.IsLoopless) (hT' : T'.IsLoopless) (G : LoopGraph B) (G' : LoopGraph B')
    (e : (homCells T.Adj G.Adj).skeleton ≃g (homCells T'.Adj G'.Adj).skeleton) :
    Nonempty (HomCell T.Adj G.Adj ≃o HomCell T'.Adj G'.Adj) := by
  have : Std.Irrefl T.Adj := ⟨hT⟩
  have : Std.Irrefl T'.Adj := ⟨hT'⟩
  unfold HomCell
  revert e
  rw [homCells_eq_morphismComplex, homCells_eq_morphismComplex]
  exact fun e => ⟨morphismComplexCongr e⟩

/-- The hypothesis on loops in `proposition_18_1_hom`: for `T = K₁°` and the graph `G` of a cycle
with four vertices with a loop at every vertex, `Hom(T, G)` is the hollow square, and it is not a
prodsimplicial flag complex. -/
theorem proposition_18_1_loops : ∃ G : LoopGraph (Fin 4),
    (∀ a b, G.Adj a b ↔ a = b ∨ (SimpleGraph.cycleGraph 4).Adj a b) ∧
    IsEmpty (homCells LoopGraph.loop.Adj G.Adj ≃o
      ProductFlagCell (homCells LoopGraph.loop.Adj G.Adj).skeleton) :=
  ⟨⟨loopedSquare, ⟨fun _ _ h => h.imp Eq.symm fun h => h.symm⟩⟩, fun _ _ => Iff.rfl,
    isEmpty_homCells_loopRel_iso_productFlagCell⟩

/-- The example after **Proposition 18.1** (p. 310): the hollow pentagon is a prodsimplicial flag
complex. The cells of `PF(C₅)` are the vertices and the edges of the cycle `C₅`. -/
theorem proposition_18_1_pentagon (S : Finset (Fin 5)) :
    IsProductCell (SimpleGraph.cycleGraph 5) S ↔
      (∃ v, S = {v}) ∨ ∃ v w, (SimpleGraph.cycleGraph 5).Adj v w ∧ S = {v, w} :=
  isProductCell_cycleGraph_five_iff

/-- The example after **Proposition 18.1** (p. 310): the hollow pentagon is not a complex
`Hom_M(A, B)`, for any sets `A` and `B` and any set `M` of maps. Already its `1`-skeleton is not the
`1`-skeleton of such a complex. -/
theorem proposition_18_1_pentagon_not_hom (M : Set (A → B)) :
    IsEmpty (morphismComplex M ≃o ProductFlagCell (SimpleGraph.cycleGraph 5)) ∧
      IsEmpty ((morphismComplex M).skeleton ≃g SimpleGraph.cycleGraph 5) :=
  ⟨isEmpty_morphismComplex_iso_pentagon M, isEmpty_skeleton_iso_cycleGraph_five M⟩

end CombinatorialAlgebraicTopology
