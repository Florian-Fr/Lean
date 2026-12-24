module

public import CombinatorialAlgebraicTopology.Chapter13.Section2Applications
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import TopComb.Evasive.GraphProperty
public import TopComb.Examples.DirectedForests
public import TopComb.Graph.LoopGraph
public import TopComb.HomPlus.Independence

/-!
# Chapter 9, Section 1: complexes of graphs

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsections 9.1.1, 9.1.3 and 9.1.4,
pp. 129–130 and 133–134: Definitions 9.1, 9.2, 9.9 and 9.10, and the complexes of combinatorial
properties.

Complexes are families of nonempty finite sets; the empty simplex of the book is not listed. A graph
is a simple graph (`SimpleGraph V`) or, if loops are allowed, a `LoopGraph V`, that is, a symmetric
relation. The set of vertices may be infinite, unless finiteness is stated.

* `Cl(G)` is `G.cliqueComplex`, and `Ind(G)` is `indepComplex G.Adj`.
* `N(G)` is `relNeighborhoodPre G.Adj`, the set `N(A)` of the common neighbours of `A` is
  `commonNeighbors G.Adj A`, and `Lo(G)` is `Lo G.Adj`, from Chapter 13, Section 2.
* The complex `Δ(C)` of a collection `C` of isomorphism classes is `classComplex s F C`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex TauCeti.SetLike TopComb TopComb.Nerve

namespace CombinatorialAlgebraicTopology

/-! ### Section 9.1.1: simplicial flag complexes -/

section Flag

variable {V : Type*}

/-- **Definition 9.1** (p. 129). The complex `Cl(G)`: its vertices are the vertices of `G`, and its
simplices are the nonempty finite sets `S` of vertices such that the induced graph `G[S]` is
complete. -/
theorem definition_9_1 (G : SimpleGraph V) :
    (∀ v, {v} ∈ G.cliqueComplex) ∧ ∀ S : Finset V,
      S ∈ G.cliqueComplex ↔ S.Nonempty ∧ G.induce (S : Set V) = ⊤ := by
  refine ⟨G.cliqueComplex.singleton_mem, fun S => ?_⟩
  rw [SimpleGraph.mem_cliqueComplex_iff, SimpleGraph.induce_eq_top]

/-- **Definition 9.1** (p. 129) for a graph with loops: the loops have no influence on `Cl(G)`, and
a set of vertices is a simplex if and only if any two different elements are adjacent. -/
theorem definition_9_1_loops (G : LoopGraph V) (S : Finset V) :
    S ∈ G.toSimple.cliqueComplex ↔ S.Nonempty ∧ ∀ v ∈ S, ∀ w ∈ S, v ≠ w → G.Adj v w := by
  rw [SimpleGraph.mem_cliqueComplex_iff]
  exact and_congr_right' ⟨fun h v hv w hw hvw => (h hv hw hvw).2,
    fun h v hv w hw hvw => ⟨hvw, h v hv w hw hvw⟩⟩

/-- The text after **Definition 9.1** (p. 129): the complexes `Cl(G)` are the flag complexes, that
is, the complexes in which every nonempty finite set of vertices with all its pairs is a simplex.
The graph is the `1`-skeleton of the complex. -/
theorem definition_9_1_flag :
    (∀ G : SimpleGraph V, G.cliqueComplex.IsFlag ∧ G.cliqueComplex.oneSkeleton = G) ∧
    ∀ K : AbstractSimplicialComplex V, K.IsFlag ↔ K.oneSkeleton.cliqueComplex = K :=
  ⟨fun G => ⟨G.isFlag_cliqueComplex, G.oneSkeleton_cliqueComplex⟩,
    fun _ => flagClosure_eq_self_iff.symm⟩

/-- The **complement** of a graph (p. 129): `(v, w)` is an edge of the complement if and only if
`v ≠ w` and `(v, w)` is not an edge of `G`. -/
theorem definition_9_2_complement (G : SimpleGraph V) (v w : V) :
    Gᶜ.Adj v w ↔ v ≠ w ∧ ¬ G.Adj v w := G.compl_adj v w

/-- **Definition 9.2** (p. 129). The independence complex `Ind(G)`: its simplices are the nonempty
finite independent sets, the sets `S` with `(v, w) ∉ E(G)` for all `v, w ∈ S`. Its vertices are the
vertices of `G` without a loop, so for a graph without loops all vertices of `G`. -/
theorem definition_9_2 (G : LoopGraph V) :
    (∀ S : Finset V, S ∈ indepComplex G.Adj ↔ S.Nonempty ∧ ∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w) ∧
      ∀ v, {v} ∈ indepComplex G.Adj ↔ ¬ G.Adj v v :=
  ⟨fun _ => mem_indepComplex, fun _ => singleton_mem_indepComplex⟩

/-- The text after **Definition 9.2** (p. 130): `Ind(G)` is `Cl` of the complement of `G`. -/
theorem definition_9_2_clique (G : SimpleGraph V) :
    indepComplex G.Adj = Gᶜ.cliqueComplex.toPreAbstractSimplicialComplex := by
  refine SetLike.ext fun S => ?_
  change _ ↔ S ∈ Gᶜ.cliqueComplex
  rw [mem_indepComplex, SimpleGraph.mem_cliqueComplex_iff]
  refine and_congr_right' ⟨fun h v hv w hw hvw => (G.compl_adj v w).2 ⟨hvw, h v hv w hw⟩,
    fun h v hv w hw hvw => ((G.compl_adj v w).1 (h hv hw hvw.ne)).2 hvw⟩

end Flag

/-! ### Section 9.1.3: complexes of combinatorial properties -/

section Properties

/-- **The complex `Δ(C)`** (Subsection 9.1.3, p. 133). The set `Ω` of combinatorial objects has the
equivalence relation `s` of isomorphism, `F` associates to each object a subset of `V`, and `C` is a
collection of isomorphism classes. A nonempty finite set is a simplex if it is contained in `F(A)`
for some object `A` whose isomorphism class is in `C`. -/
def classComplex {Ω V : Type*} (s : Setoid Ω) (F : Ω → Set V) (C : Set (Quotient s)) :
    PreAbstractSimplicialComplex V where
  faces := {σ | σ.Nonempty ∧ ∃ A : Ω, Quotient.mk s A ∈ C ∧ (σ : Set V) ⊆ F A}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ hτσ hτ =>
    ⟨hτ, hσ.2.imp fun _ hA => ⟨hA.1, (Finset.coe_subset.2 hτσ).trans hA.2⟩⟩⟩

/-- The simplices of `Δ(C)` (Subsection 9.1.3, p. 133). -/
theorem mem_classComplex {Ω V : Type*} {s : Setoid Ω} {F : Ω → Set V} {C : Set (Quotient s)}
    {σ : Finset V} :
    σ ∈ classComplex s F C ↔ σ.Nonempty ∧ ∃ A : Ω, Quotient.mk s A ∈ C ∧ (σ : Set V) ⊆ F A := by
  rfl

/-- The isomorphism relation on the graphs with a given set of vertices. -/
abbrev graphSetoid (V : Type*) : Setoid (SimpleGraph V) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun _ => ⟨.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- A directed graph with the vertex set `V`, in which every edge has two different ends. -/
abbrev DirectedGraph (V : Type*) := {r : V → V → Prop // ∀ v, ¬ r v v}

/-- The isomorphism relation on the directed graphs with a given set of vertices. -/
abbrev directedGraphSetoid (V : Type*) : Setoid (DirectedGraph V) where
  r G H := Nonempty (G.1 ≃r H.1)
  iseqv := ⟨fun _ => ⟨.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- For a property of objects that is invariant under isomorphism, the class of an object is one of
the classes of the property if and only if the object has the property. -/
theorem mk_mem_classes_iff {Ω : Type*} {s : Setoid Ω} {𝒢 : Set Ω}
    (h : ∀ ⦃A B : Ω⦄, s A B → A ∈ 𝒢 → B ∈ 𝒢) {A : Ω} :
    Quotient.mk s A ∈ Quotient.mk s '' 𝒢 ↔ A ∈ 𝒢 :=
  ⟨fun ⟨_, hB, e⟩ => h (Quotient.exact e) hB, fun hA => ⟨A, hA, rfl⟩⟩

/-- **Complexes of graph properties** (Subsection 9.1.3, p. 133). Let `Ω` be the set of the graphs
with `n` vertices, and let `F` send a graph to its set of edges. A graph property `𝒢` gives the
complex of the nonempty sets of edges that are contained in a graph with the property. -/
theorem classComplex_graphProperty {n : ℕ} {𝒢 : Set (SimpleGraph (Fin n))}
    (h𝒢 : IsGraphProperty 𝒢) {S : Finset (PotentialEdge (Fin n))} :
    S ∈ classComplex (graphSetoid _) edgeOracle (Quotient.mk (graphSetoid _) '' 𝒢) ↔
      S.Nonempty ∧ ∃ G ∈ 𝒢, graphOfEdges (S : Set _) ≤ G := by
  rw [mem_classComplex]
  refine and_congr_right' (exists_congr fun G => and_congr
    (mk_mem_classes_iff (s := graphSetoid _) h𝒢) ⟨fun h => ?_, fun h => ?_⟩)
  · simpa using graphOfEdges_mono h
  · rw [← SimpleGraph.edgeSet_subset_edgeSet, edgeSet_graphOfEdges] at h
    exact fun e he => h ⟨e, he, rfl⟩

/-- **Complexes of graph properties** (Subsection 9.1.3, p. 133): if the property is closed under
the removal of edges, then the simplices are the nonempty sets of edges of the graphs with the
property. This is the complex of Definition 13.2. -/
theorem classComplex_monotone {n : ℕ} {𝒢 : Set (SimpleGraph (Fin n))} (h𝒢 : IsGraphProperty 𝒢)
    (h : IsLowerSet 𝒢) :
    classComplex (graphSetoid _) edgeOracle (Quotient.mk (graphSetoid _) '' 𝒢) =
      graphPropertyComplex 𝒢 h := by
  refine SetLike.ext fun S => ?_
  rw [classComplex_graphProperty h𝒢, mem_graphPropertyComplex]
  exact and_congr_right' ⟨fun ⟨_, hG, hS⟩ => h hS hG, fun hS => ⟨_, hS, le_rfl⟩⟩

/-- **The complex of disconnected graphs** (Subsection 9.1.3, p. 133): for the property of being
disconnected, `Δ(C)` is the complex `DG_n` of Definition 13.14. -/
theorem classComplex_disconnected (n : ℕ) :
    classComplex (graphSetoid _) SimpleGraph.edgeSet
      (Quotient.mk (graphSetoid _) '' {G : SimpleGraph (Fin n) | ¬ G.Preconnected}) = DG n := by
  refine SetLike.ext fun S => ?_
  rw [mem_classComplex, mem_disconnectedGraphComplex]
  refine and_congr_right' ⟨fun ⟨G, hG, hS⟩ => ⟨fun e he => G.not_isDiag_of_mem_edgeSet (hS he),
    fun hc => (mk_mem_classes_iff ?_).1 hG (hc.mono fun a b hab => ?_)⟩,
    fun ⟨hd, hS⟩ => ⟨SimpleGraph.fromEdgeSet (S : Set _), ⟨_, hS, rfl⟩, fun e he => ?_⟩⟩
  · exact fun A B ⟨e⟩ hA hB => hA (e.preconnected_iff.2 hB)
  · exact hS ((SimpleGraph.fromEdgeSet_adj _).1 hab).1
  · rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨he, hd e he⟩

/-- **The complex of disconnected graphs** (Subsection 9.1.3, p. 133) is homotopy equivalent to the
order complex of the proper part of the partition lattice `Π_n`. -/
theorem classComplex_disconnected_homotopyEquiv (n : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv (Poly (DG n))
      (Realization (orderComplex (properPart (Setoid (Fin n)))))) :=
  (proposition_13_15_homotopyEquiv n).map
    (orderComplexFaceHomeomorph (DG n)).symm.toHomotopyEquiv.trans

/-- **The complex of directed forests** (Subsection 9.1.3, p. 133). Let `Ω` be the set of the
directed graphs with `n` vertices, and let `F` send a directed graph to its set of edges, a set of
pairs `(i, j)` with `i ≠ j`. For the property of being a directed forest, `Δ(C)` is the complex
whose simplices are the edge sets of directed forests. -/
theorem classComplex_directedForests (n : ℕ) :
    classComplex (directedGraphSetoid (Fin n)) (fun G => {p | G.1 p.1 p.2})
      (Quotient.mk (directedGraphSetoid _) '' {G | IsDirectedForest {p | G.1 p.1 p.2}}) =
        directedForestComplex (Fin n) := by
  refine SetLike.ext fun S => ?_
  rw [mem_classComplex, mem_directedForestComplex]
  refine and_congr_right' ⟨fun ⟨G, hG, hS⟩ =>
    ((mk_mem_classes_iff ?_).1 hG).mono hS,
    fun hS => ⟨⟨fun a b => (a, b) ∈ S, fun v hv => hS.ne hv rfl⟩, ⟨_, hS, rfl⟩, fun _ h => h⟩⟩
  rintro A B ⟨e⟩ ⟨h₁, h₂⟩
  refine ⟨fun a b c ha hb => e.symm.injective (h₁ (e.symm.map_rel_iff.2 ha)
    (e.symm.map_rel_iff.2 hb)), fun v hv => h₂ (e.symm v) ?_⟩
  exact Relation.TransGen.lift e.symm (fun a b hab => e.symm.map_rel_iff.2 hab) _ _ hv

end Properties

/-! ### Section 9.1.4: the neighborhood and Lovász complexes -/

section Neighborhood

variable {V : Type*}

/-- **Definition 9.9** (p. 133). The neighborhood complex `N(G)`: its simplices are the nonempty
finite sets of vertices that have a common neighbor, and its vertices are the vertices of `G` with a
neighbor, the nonisolated ones. A loop makes a vertex its own neighbor. -/
theorem definition_9_9 (G : LoopGraph V) :
    (∀ S : Finset V, S ∈ relNeighborhoodPre G.Adj ↔ S.Nonempty ∧ ∃ w, ∀ v ∈ S, G.Adj v w) ∧
      ∀ v, {v} ∈ relNeighborhoodPre G.Adj ↔ ∃ w, G.Adj v w :=
  ⟨fun _ => mem_relNeighborhoodPre, fun _ => by simp [mem_relNeighborhoodPre]⟩

variable [Fintype V] (G : LoopGraph V) [DecidableRel G.Adj]

/-- The set `N(v)` of the neighbors of `v` (p. 134). -/
def neighborSet (v : V) : Finset V := univ.filter fun x => G.Adj v x

/-- The set `N(A)` of the common neighbors of `A` is the intersection of the sets `N(v)` for
`v ∈ A` (p. 134). -/
theorem definition_9_9_commonNeighbors [DecidableEq V] (A : Finset V) :
    commonNeighbors G.Adj A = A.inf (neighborSet G) := by
  ext x
  simp [mem_commonNeighbors, Finset.mem_inf, neighborSet]

/-- The text after **Definition 9.9** (p. 134): the maximal simplices of `N(G)` are the maximal ones
among the nonempty sets `N(v)`. -/
theorem definition_9_9_maximal (S : Finset V) :
    Maximal (· ∈ relNeighborhoodPre G.Adj) S ↔
      Maximal (fun T => T.Nonempty ∧ ∃ v, T = neighborSet G v) S := by
  have hN : ∀ v, (neighborSet G v).Nonempty → neighborSet G v ∈ relNeighborhoodPre G.Adj :=
    fun v hv => ⟨hv, v, fun a ha => LoopGraph.adj_symm (by simpa [neighborSet] using ha)⟩
  have hle : ∀ T ∈ relNeighborhoodPre G.Adj, ∃ v, T ⊆ neighborSet G v := fun T ⟨_, v, hv⟩ =>
    ⟨v, fun a ha => by simpa [neighborSet] using LoopGraph.adj_symm (hv a ha)⟩
  constructor
  · intro h
    obtain ⟨v, hv⟩ := hle S h.1
    have hne := h.1.1.mono hv
    refine ⟨⟨h.1.1, v, hv.antisymm (h.2 (hN v hne) hv)⟩, ?_⟩
    rintro _ ⟨hw, w, rfl⟩ hS
    exact h.2 (hN w hw) hS
  · rintro ⟨⟨hv, v, rfl⟩, h⟩
    refine ⟨hN v hv, fun T hT hS => ?_⟩
    obtain ⟨w, hw⟩ := hle T hT
    exact hw.trans (h ⟨hT.1.mono hw, w, rfl⟩ (hS.trans hw))

/-- The text after **Definition 9.9** (p. 134): `N` is an order-reversing map from the poset of the
faces of `N(G)` to itself, `N³ = N`, and `N²(A) ⊇ A` for every set `A` of vertices. -/
theorem definition_9_9_operator :
    Antitone (commonNeighborsFace G.Adj) ∧
    (∀ A : Face (relNeighborhoodPre G.Adj),
      (commonNeighborsFace G.Adj A).1 = commonNeighbors G.Adj A.1) ∧
    (∀ A : Finset V, commonNeighbors G.Adj (commonNeighbors G.Adj (commonNeighbors G.Adj A)) =
      commonNeighbors G.Adj A) ∧
    ∀ A : Finset V, A ⊆ commonNeighbors G.Adj (commonNeighbors G.Adj A) :=
  ⟨commonNeighborsFace_antitone _, fun _ => rfl, commonNeighbors_commonNeighbors_commonNeighbors,
    subset_commonNeighbors_commonNeighbors⟩

/-- **Definition 9.10** (p. 134). The Lovász complex `Lo(G)` is the order complex of the poset
`N(F(N(G)))`: its simplices are the nonempty finite chains of faces of `N(G)` of the form `N(A)`. -/
theorem definition_9_10 {S : Finset (Face (relNeighborhoodPre G.Adj))} :
    S ∈ Lo G.Adj ↔ S.Nonempty ∧ IsChain (· ≤ ·) (S : Set (Face (relNeighborhoodPre G.Adj))) ∧
      ∀ A ∈ S, A ∈ Set.range (commonNeighborsFace G.Adj) := by
  refine mem_fullSub_orderComplex.trans (and_congr_right' (and_congr_left' ?_))
  exact ⟨fun h A hA B hB _ => h A hA B hB, fun h A hA B hB => h.total hA hB⟩

/-- The text after **Definition 9.10** (p. 134): the barycentric subdivision `Bd(N(G))` collapses
onto `Lo(G)`; see Proposition 13.16. -/
theorem definition_9_10_collapse :
    CollapsesTo (barycentricSubdivision (relNeighborhoodPre G.Adj)).toPreAbstractSimplicialComplex
      (Lo G.Adj) := proposition_13_16 G.Adj

end Neighborhood

end CombinatorialAlgebraicTopology
