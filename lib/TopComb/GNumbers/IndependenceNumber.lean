module

public import TopComb.Combinatorics.SpreadFamilies
public import TopComb.Expansion.Graph
public import TopComb.FaceNumbers.CohenMacaulay

/-!
# The independence number of the graph of a complex

* `TopComb.GNumbers.sq_card_le_indepNum_mul`: **Turán's bound for the independence number**: a
  graph with `n` vertices and `m` edges satisfies `n ^ 2 ≤ α (n + 2 m)`.
* `TopComb.GNumbers.vertexGraph L`: the graph of the vertices and edges of a complex.
* `TopComb.GNumbers.card_edgeSet_vertexGraph`: the number of its edges is `f_1`.
* `TopComb.GNumbers.sq_faceCount_zero_le`: `f_0 ^ 2 ≤ α (f_0 + 2 f_1)` for a finite complex.

## References

* P. Turán, *On an extremal problem in graph theory*, Mat. Fiz. Lapok 48 (1941), 436–452.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.GNumbers

/-- **Turán's bound for the independence number**: a graph with `n` vertices and `m` edges satisfies
`n ^ 2 ≤ α (n + 2 m)`, where `α` is the independence number. -/
theorem sq_card_le_indepNum_mul {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    Fintype.card V ^ 2 ≤ G.indepNum * (Fintype.card V + 2 * Fintype.card G.edgeSet) := by
  classical
  have h1 := sq_card_le_cliqueNum_mul Gᶜ
  have h2 : (Finset.univ.filter fun p : V × V => ¬ Gᶜ.Adj p.1 p.2).card =
      Fintype.card V + 2 * Fintype.card G.edgeSet := by
    have h3 : (Finset.univ.filter fun p : V × V => ¬ Gᶜ.Adj p.1 p.2) =
        (Finset.univ.filter fun p : V × V => p.1 = p.2) ∪
          Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        SimpleGraph.compl_adj]
      tauto
    have h4 : (Finset.univ.filter fun p : V × V => p.1 = p.2).card = Fintype.card V := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      simp
    have h5 : (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).card =
        2 * Fintype.card G.edgeSet := by
      have h6 := G.sum_degrees_eq_twice_card_edges
      rw [SimpleGraph.edgeFinset, Set.toFinset_card,
        ← @Nat.card_eq_fintype_card _ (_)] at h6
      rw [← Nat.card_eq_fintype_card, ← h6]
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.card_filter, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    rw [h3, Finset.card_union_of_disjoint, h4, h5]
    refine Finset.disjoint_filter.mpr fun p _ hp h => ?_
    exact G.loopless.irrefl p.2 (hp ▸ h)
  rwa [h2, SimpleGraph.cliqueNum_compl] at h1

section Complex

variable {ι : Type*} [DecidableEq ι]

/-- The graph of a complex: its vertices are the vertices of `L`, and two of them are adjacent if
they form an edge of `L`. -/
abbrev vertexGraph (L : PreAbstractSimplicialComplex ι) : SimpleGraph {v | {v} ∈ L} :=
  (Expansion.skeletonGraph L.faces).induce {v | {v} ∈ L}

variable {L : PreAbstractSimplicialComplex ι}

theorem vertexGraph_adj {v w : {v | {v} ∈ L}} :
    (vertexGraph L).Adj v w ↔ v.1 ≠ w.1 ∧ {v.1, w.1} ∈ L := Iff.rfl

omit [DecidableEq ι] in
theorem card_vertices_eq [Fintype {v | {v} ∈ L}] : Fintype.card {v | {v} ∈ L} = L.faceCount 0 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, faceCount_def,
    ← Set.ncard_image_of_injective _ (Finset.singleton_injective (α := ι))]
  congr 1
  ext s
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨hv, Finset.card_singleton v⟩
  · rintro ⟨hs, hc⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    exact ⟨v, hs, rfl⟩

/-- The number of the edges of the graph of a complex. -/
theorem card_edgeSet_vertexGraph [Fintype (vertexGraph L).edgeSet] :
    Fintype.card (vertexGraph L).edgeSet = L.faceCount 1 := by
  have h1 (u v : {v | {v} ∈ L}) : (Sym2.map Subtype.val s(u, v)).toFinset = {u.1, v.1} := by
    ext x
    simp [Sym2.mem_toFinset]
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, faceCount_def,
    ← Set.InjOn.ncard_image (f := fun e : Sym2 {v | {v} ∈ L} => (e.map Subtype.val).toFinset)]
  · congr 1
    ext s
    constructor
    · rintro ⟨e, he, rfl⟩
      induction e with | _ u v => ?_
      have he' : (vertexGraph L).Adj u v := he
      dsimp only
      rw [h1]
      exact ⟨(vertexGraph_adj.mp he').2, Finset.card_pair (vertexGraph_adj.mp he').1⟩
    · rintro ⟨hs, hc⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc
      have hu : {u} ∈ L := (L.isRelLowerSet_faces hs).2 (by simp) (Finset.singleton_nonempty u)
      have hv : {v} ∈ L := (L.isRelLowerSet_faces hs).2 (by simp) (Finset.singleton_nonempty v)
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), vertexGraph_adj.mpr ⟨huv, hs⟩, h1 _ _⟩
  · intro e _ e' _ hee
    refine Sym2.map.injective Subtype.val_injective (Sym2.ext fun x => ?_)
    rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset]
    exact Finset.ext_iff.mp hee x

/-- **Turán's bound for complexes**: `f_0 ^ 2 ≤ α (f_0 + 2 f_1)`, where `α` is the independence
number of the graph of the complex. -/
theorem sq_faceCount_zero_le [Finite ι] : L.faceCount 0 ^ 2 ≤
    (vertexGraph L).indepNum * (L.faceCount 0 + 2 * L.faceCount 1) := by
  classical
  have := Fintype.ofFinite {v | {v} ∈ L}
  have h := sq_card_le_indepNum_mul (vertexGraph L)
  rwa [card_vertices_eq, card_edgeSet_vertexGraph] at h

end Complex

end TopComb.GNumbers
