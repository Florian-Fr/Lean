module

public import TopComb.GraphComplexes.EdgeSplitting
public import TopComb.CohenMacaulay.Matroid
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The graphic matroid and complexes of forests

Let `G` be a simple graph on a finite set `V`. The sets of edges of `G` without cycles are the
independent sets of a matroid, the **graphic matroid** `TopComb.GraphComplexes.graphicMatroid G`.
Here it is a matroid on the potential edges of `V`, with ground set the edges of `G`. The complex of
its independent sets is the complex of the forests in `G`.

* `TopComb.GraphComplexes.eRank_graphicMatroid_add_one`: if `G` is connected, the rank is
  `|V| - 1`.
* `TopComb.GraphComplexes.isColoop_graphicMatroid_iff`: the coloops are the bridges of `G`.
* `TopComb.GraphComplexes.forestComplex V`: the complex of the forests on `V`, i.e. of the graphs
  without cycles, as the complex of a monotone graph property.
* `TopComb.GraphComplexes.nonempty_homotopyEquiv_forestComplex`: for `|V| = d + 2` it is homotopy
  equivalent to a wedge of spheres of dimension `d = |V| - 2`. Their number, the absolute value of
  the reduced Euler characteristic, is positive for `|V| ≥ 3`
  (`TopComb.GraphComplexes.matroidSphereNumber_top_pos`).
* `TopComb.GraphComplexes.isHomotopyCohenMacaulay_forestComplex`: the complex is homotopy
  Cohen–Macaulay.

## References

* A. Björner, *The homology and shellability of matroids and geometric lattices*, in: Matroid
  applications, Cambridge University Press, 1992, 226–283.
-/

@[expose] public section

open TauCeti PreAbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.GraphComplexes

variable {V : Type*}

theorem graphOfEdges_insert {x y : V} (h : x ≠ y) (S : Set (PotentialEdge V)) :
    graphOfEdges (insert (potentialEdge h) S) = graphOfEdges S ⊔ SimpleGraph.edge x y := by
  ext u v
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  by_cases huv : u = v
  · subst huv
    simp
  rw [graphOfEdges_adj_of_ne huv, graphOfEdges_adj_of_ne huv, Set.mem_insert_iff,
    potentialEdge_eq_iff huv h]
  tauto

theorem ncard_edgeSet_graphOfEdges (S : Set (PotentialEdge V)) :
    (graphOfEdges S).edgeSet.ncard = S.ncard := by
  rw [edgeSet_graphOfEdges, Set.ncard_image_of_injective _ Subtype.val_injective]

variable [Finite V]

/-- A forest with fewer edges than a second forest can be extended by an edge of the second. -/
theorem exists_insert_isAcyclic {I J : Set (PotentialEdge V)} (hI : (graphOfEdges I).IsAcyclic)
    (hJ : (graphOfEdges J).IsAcyclic) (h : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ (graphOfEdges (insert e I)).IsAcyclic := by
  by_contra! hcon
  -- the end points of the edges of `J` are connected in `I`
  have hreach : ∀ u v, (graphOfEdges J).Reachable u v → (graphOfEdges I).Reachable u v := by
    rintro u v ⟨p⟩
    induction p with
    | nil => exact .rfl
    | @cons u v w huv p ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      obtain ⟨hne, he⟩ := graphOfEdges_adj.1 huv
      by_cases heI : potentialEdge hne ∈ I
      · exact ((graphOfEdges_adj_of_ne hne).2 heI).reachable
      · by_contra hr
        refine hcon _ he heI ?_
        rw [graphOfEdges_insert]
        exact hI.sup_edge_of_not_reachable hr
  have hcomp : Nat.card (graphOfEdges I).ConnectedComponent ≤
      Nat.card (graphOfEdges J).ConnectedComponent := by
    refine Nat.card_le_card_of_surjective (SimpleGraph.ConnectedComponent.lift
      (fun v => (graphOfEdges I).connectedComponentMk v) fun v w p _ =>
        SimpleGraph.ConnectedComponent.eq.2 (hreach v w ⟨p⟩)) fun c => ?_
    obtain ⟨v, rfl⟩ := c.exists_rep
    exact ⟨(graphOfEdges J).connectedComponentMk v, rfl⟩
  have h1 := hI.ncard_edgeSet_add_card_connectedComponent
  have h2 := hJ.ncard_edgeSet_add_card_connectedComponent
  rw [ncard_edgeSet_graphOfEdges] at h1 h2
  omega

/-- **The graphic matroid** of a simple graph `G` on a finite set. Its ground set is the set of the
edges of `G`, and a set of edges is independent if it contains no cycle. -/
def graphicMatroid (G : SimpleGraph V) : Matroid (PotentialEdge V) :=
  (IndepMatroid.ofFinite (E := edgeOracle G) (Set.toFinite _)
    (fun S => S ⊆ edgeOracle G ∧ (graphOfEdges S).IsAcyclic)
    ⟨Set.empty_subset _, by rw [graphOfEdges_empty]; exact SimpleGraph.isAcyclic_bot⟩
    (fun _ _ hJ hIJ => ⟨hIJ.trans hJ.1, hJ.2.anti (graphOfEdges_mono hIJ)⟩)
    (fun _ _ hI hJ h => by
      obtain ⟨e, he, heI, hac⟩ := exists_insert_isAcyclic hI.2 hJ.2 h
      exact ⟨e, he, heI, Set.insert_subset (hJ.1 he) hI.1, hac⟩)
    fun _ hI => hI.1).matroid

variable {G : SimpleGraph V}

@[simp]
theorem graphicMatroid_ground : (graphicMatroid G).E = edgeOracle G := rfl

@[simp]
theorem graphicMatroid_indep_iff {S : Set (PotentialEdge V)} :
    (graphicMatroid G).Indep S ↔ S ⊆ edgeOracle G ∧ (graphOfEdges S).IsAcyclic := Iff.rfl

instance : (graphicMatroid G).Finite := ⟨Set.toFinite _⟩

/-- The rank of the graphic matroid of a connected graph is `|V| - 1`. -/
theorem eRank_graphicMatroid_add_one (hG : G.Connected) :
    (graphicMatroid G).eRank + 1 = Nat.card V := by
  have := hG.nonempty
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB⟩ := (graphicMatroid G).exists_isBase
    have h := (graphicMatroid_indep_iff.1 hB.indep).2.ncard_edgeSet_add_one_le_card
    rw [ncard_edgeSet_graphOfEdges] at h
    rw [← hB.encard_eq_eRank, ← (Set.toFinite B).cast_ncard_eq]
    exact_mod_cast h
  · obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    have hi : (graphicMatroid G).Indep (edgeOracle T) :=
      ⟨fun e he => SimpleGraph.edgeSet_mono hTG he, by
        rw [graphOfEdges_edgeOracle]; exact hT.isAcyclic⟩
    have h : (edgeOracle T).ncard + 1 = Nat.card V := by
      rw [← ncard_edgeSet_graphOfEdges, graphOfEdges_edgeOracle]
      exact hT.ncard_edgeSet_add_one
    rw [← h, Nat.cast_add, (Set.toFinite _).cast_ncard_eq, Nat.cast_one]
    exact add_le_add_left hi.encard_le_eRank 1

/-- The coloops of the graphic matroid are the bridges of the graph. -/
theorem isColoop_graphicMatroid_iff {e : PotentialEdge V} :
    (graphicMatroid G).IsColoop e ↔ e.1 ∈ G.edgeSet ∧ G.IsBridge e.1 := by
  obtain ⟨x, y, hxy, rfl⟩ := exists_eq_potentialEdge e
  change _ ↔ s(x, y) ∈ G.edgeSet ∧ G.IsBridge s(x, y)
  constructor
  · intro h
    refine ⟨h.mem_ground, SimpleGraph.isBridge_iff.2 fun hr => ?_⟩
    obtain ⟨F, hFG, hF, hFr⟩ := (G.deleteEdges {s(x, y)}).exists_isAcyclic_reachable_eq_le
    have hi : (graphicMatroid G).Indep (edgeOracle F) :=
      ⟨fun e he => SimpleGraph.edgeSet_mono (hFG.trans (G.deleteEdges_le _)) he, by
        rwa [graphOfEdges_edgeOracle]⟩
    have h1 := (graphicMatroid_indep_iff.1 (h.insert_indep_of_indep hi)).2
    rw [graphOfEdges_insert, graphOfEdges_edgeOracle, SimpleGraph.isAcyclic_sup_fromEdgeSet_iff]
      at h1
    rcases h1.2 (by rw [hFr]; exact hr) with h2 | h2
    · exact hxy h2
    · have := hFG h2
      simp at this
  · rintro ⟨hG, hb⟩
    rw [Matroid.isColoop_iff_forall_mem_isBase]
    intro B hB
    by_contra heB
    have hBi := graphicMatroid_indep_iff.1 hB.indep
    refine heB (hB.mem_of_insert_indep ⟨Set.insert_subset hG hBi.1, ?_⟩)
    rw [graphOfEdges_insert]
    refine hBi.2.sup_edge_of_not_reachable fun hr => SimpleGraph.isBridge_iff.1 hb (hr.mono ?_)
    intro u v huv
    obtain ⟨hne, hmem⟩ := graphOfEdges_adj.1 huv
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨hBi.1 hmem, fun h => heB ?_⟩
    have h' : potentialEdge hne = potentialEdge hxy := Subtype.ext h
    exact h' ▸ hmem

variable (V) in
/-- **The complex of forests**: the simplices are the sets of edges without cycles. -/
def forestComplex : PreAbstractSimplicialComplex (PotentialEdge V) :=
  graphPropertyComplex {G : SimpleGraph V | G.IsAcyclic} fun _ _ h hG => hG.anti h

omit [Finite V] in
theorem mem_forestComplex {S : Finset (PotentialEdge V)} : S ∈ forestComplex V ↔
    S.Nonempty ∧ (graphOfEdges (S : Set (PotentialEdge V))).IsAcyclic := Iff.rfl

/-- The complex of forests is the complex of the graphic matroid of the complete graph. -/
theorem forestComplex_eq_matroidComplex :
    forestComplex V = matroidComplex (graphicMatroid (⊤ : SimpleGraph V)) := by
  refine SetLike.ext fun S => ?_
  rw [mem_forestComplex, mem_matroidComplex, graphicMatroid_indep_iff]
  refine and_congr_right fun _ => (and_iff_right fun e _ => ?_).symm
  obtain ⟨x, y, hxy, rfl⟩ := exists_eq_potentialEdge e
  exact (potentialEdge_mem_edgeOracle hxy).2 hxy

/-- The rank of the graphic matroid of the complete graph on `d + 2` points. -/
theorem eRank_graphicMatroid_top {d : ℕ} (hV : Nat.card V = d + 2) :
    (graphicMatroid (⊤ : SimpleGraph V)).eRank = d + 1 := by
  have : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  have h := eRank_graphicMatroid_add_one (G := (⊤ : SimpleGraph V)) SimpleGraph.connected_top
  rw [hV] at h
  exact ENat.add_left_injective_of_ne_top ENat.one_ne_top (h.trans (by push_cast; ring))

/-- For at least three vertices the number of spheres is positive. -/
theorem matroidSphereNumber_top_pos (hV : 3 ≤ Nat.card V) :
    0 < matroidSphereNumber (graphicMatroid (⊤ : SimpleGraph V)) := by
  classical
  have := Fintype.ofFinite V
  refine matroidSphereNumber_pos_iff.2 fun e he => ?_
  obtain ⟨x, y, hxy, rfl⟩ := exists_eq_potentialEdge e
  -- a third vertex gives a path of length two
  obtain ⟨z, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {x, y}) (t := Finset.univ)
    (by rw [Finset.card_pair hxy, Finset.card_univ, ← Nat.card_eq_fintype_card]; omega)
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or, true_and] at hz
  refine SimpleGraph.isBridge_iff.1 (isColoop_graphicMatroid_iff.1 he).2 ?_
  refine (SimpleGraph.Adj.reachable (v := z) ?_).trans (SimpleGraph.Adj.reachable ?_)
  · simp [SimpleGraph.deleteEdges_adj, Ne.symm hz.1, hz.2, hxy]
  · simp [SimpleGraph.deleteEdges_adj, hz.1, hz.2]

/-- **The complex of forests is homotopy Cohen–Macaulay.** -/
theorem isHomotopyCohenMacaulay_forestComplex [DecidableEq (PotentialEdge V)] :
    IsHomotopyCohenMacaulay (forestComplex V) := by
  rw [forestComplex_eq_matroidComplex]
  exact isHomotopyCohenMacaulay_matroidComplex _

/-- **The complex of forests** on a set with `d + 2` elements is homotopy equivalent to a wedge of
spheres of dimension `d`. -/
theorem nonempty_homotopyEquiv_forestComplex {d : ℕ} (hV : Nat.card V = d + 2) :
    Nonempty (Nerve.Poly (forestComplex V) ≃ₕ TopCat.sphereBouquet
      (matroidSphereNumber (graphicMatroid (⊤ : SimpleGraph V))) d) := by
  rw [forestComplex_eq_matroidComplex]
  exact nonempty_homotopyEquiv_sphereBouquet_matroidComplex (eRank_graphicMatroid_top hV)

end TopComb.GraphComplexes
