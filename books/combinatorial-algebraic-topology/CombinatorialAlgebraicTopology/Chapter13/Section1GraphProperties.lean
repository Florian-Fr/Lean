module

public import TopComb.Evasive.GraphProperty
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Chapter 13, Section 1: evasiveness of graph properties

D. N. Kozlov, *Combinatorial Algebraic Topology*, Sections 13.1.1 and 13.1.2, pp. 225–231:
monotone graph properties, their complexes, and evasiveness.

Graphs with `n` vertices are the simple graphs on `Fin n`. The potential edges are the unordered
pairs of different vertices (`PotentialEdge (Fin n)`), and `edgeOracle G` is the set of the edges of
`G`. A strategy is a decision tree `T : DecisionTree (PotentialEdge (Fin n)) Bool`; for the graph
`G` it gives the answer `T.run (edgeOracle G)` after `T.queries (edgeOracle G)` questions of the
form "is the edge `(i, j)` in `G`?".
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb

namespace CombinatorialAlgebraicTopology

variable {n : ℕ} {𝒢 : Set (SimpleGraph (Fin n))}

/-- **Definition 13.1** (p. 225). A set `𝒢` of graphs with `n` vertices is a **monotone** graph
property if it is a graph property, that is, invariant under isomorphism, and closed under the
removal of edges. -/
def IsMonotoneGraphProperty (𝒢 : Set (SimpleGraph (Fin n))) : Prop :=
  IsGraphProperty 𝒢 ∧ ∀ G ∈ 𝒢, ∀ e ∈ G.edgeSet, G.deleteEdges {e} ∈ 𝒢

/-- The text before **Definition 13.1** (p. 225): graph properties are the sets of labeled graphs
that are closed under the action of the symmetric group. -/
theorem definition_13_1_perm :
    IsGraphProperty 𝒢 ↔ ∀ σ : Equiv.Perm (Fin n), ∀ G ∈ 𝒢, G.map σ.toEmbedding ∈ 𝒢 :=
  isGraphProperty_iff_perm

/-- **Definition 13.1** (p. 225): a graph property is monotone if and only if it contains with a
graph all its subgraphs with the same vertices. -/
theorem definition_13_1 :
    IsMonotoneGraphProperty 𝒢 ↔ IsGraphProperty 𝒢 ∧ ∀ G ∈ 𝒢, ∀ H ≤ G, H ∈ 𝒢 :=
  and_congr_right' (isLowerSet_iff_deleteEdges.symm.trans
    ⟨fun h _ hG _ hH => h hH hG, fun h G _ hH hG => h G hG _ hH⟩)

theorem IsMonotoneGraphProperty.isLowerSet (h : IsMonotoneGraphProperty 𝒢) : IsLowerSet 𝒢 :=
  isLowerSet_iff_deleteEdges.2 h.2

/-- The text after **Definition 13.1** (p. 225): the property of being disconnected is monotone. -/
theorem definition_13_1_disconnected :
    IsMonotoneGraphProperty {G : SimpleGraph (Fin n) | ¬ G.Connected} :=
  definition_13_1.2 ⟨fun _ _ ⟨e⟩ hG hH => hG (e.connected_iff.2 hH),
    fun _ hG _ hle hH => hG (hH.mono hle)⟩

/-- **Definition 13.2** (pp. 225–226). The complex `Δ(𝒢)` of a monotone graph property `𝒢`: its
points are the potential edges, and a nonempty set of potential edges is a simplex if the graph with
these edges has the property. -/
def monotoneComplex (𝒢 : Set (SimpleGraph (Fin n))) (h : IsMonotoneGraphProperty 𝒢) :
    PreAbstractSimplicialComplex (PotentialEdge (Fin n)) :=
  graphPropertyComplex 𝒢 h.isLowerSet

/-- **Definition 13.2** (pp. 225–226): the simplices of `Δ(𝒢)`. -/
theorem definition_13_2 (h : IsMonotoneGraphProperty 𝒢) {S : Finset (PotentialEdge (Fin n))} :
    S ∈ monotoneComplex 𝒢 h ↔ S.Nonempty ∧ graphOfEdges (S : Set (PotentialEdge (Fin n))) ∈ 𝒢 :=
  Iff.rfl

/-- **Definition 13.2** (pp. 225–226): there are `n.choose 2` potential edges. -/
theorem definition_13_2_card : Nat.card (PotentialEdge (Fin n)) = n.choose 2 := by
  rw [natCard_potentialEdge, Nat.card_fin]

/-- **Definition 13.2** (pp. 225–226): if some graph with the property has an edge, all potential
edges are vertices of `Δ(𝒢)`. -/
theorem definition_13_2_vertices (h : IsMonotoneGraphProperty 𝒢) (hne : ∃ G ∈ 𝒢, G ≠ ⊥)
    (e : PotentialEdge (Fin n)) : {e} ∈ monotoneComplex 𝒢 h := by
  obtain ⟨G, hG, hG'⟩ := hne
  obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.1 hG'
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ c d =>
    have hcd : c ≠ d := by simpa using he
    obtain ⟨σ, hc, hd⟩ : ∃ σ : Equiv.Perm (Fin n), σ a = c ∧ σ b = d := by
      refine ⟨Equiv.swap (Equiv.swap a c b) d * Equiv.swap a c, ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne _ hcd]
        intro hc
        exact G.ne_of_adj hab ((Equiv.swap a c).injective
          (by rw [Equiv.swap_apply_left, ← hc]))
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    refine (definition_13_2 h).2 ⟨Finset.singleton_nonempty _,
      h.isLowerSet ?_ (definition_13_1_perm.1 h.1 σ G hG)⟩
    rw [← SimpleGraph.edgeSet_subset_edgeSet, edgeSet_graphOfEdges]
    rintro _ ⟨f, hf, rfl⟩
    rw [Finset.mem_coe, Finset.mem_singleton] at hf
    subst hf
    exact (SimpleGraph.map_adj _ _ _ _).2 ⟨a, b, hab, hc, hd⟩

/-- The text after **Definition 13.2** (p. 226): if no graph has the property, `Δ(𝒢)` has no
simplices. -/
theorem definition_13_2_void (h : IsMonotoneGraphProperty (∅ : Set (SimpleGraph (Fin n)))) :
    monotoneComplex ∅ h = ⊥ :=
  eq_bot_iff.2 fun _ hS => ((definition_13_2 h).1 hS).2.elim

/-- The text after **Definition 13.2** (p. 226): if all graphs have the property, `Δ(𝒢)` is the full
simplex on the potential edges. For `n ≥ 2` the set of all `n.choose 2` potential edges is a
simplex. -/
theorem definition_13_2_full (h : IsMonotoneGraphProperty (Set.univ : Set (SimpleGraph (Fin n))))
    {S : Finset (PotentialEdge (Fin n))} : S ∈ monotoneComplex Set.univ h ↔ S.Nonempty :=
  and_iff_left (Set.mem_univ _)

/-- The text before **Definition 13.3** (p. 226): no question is needed if and only if the graph
property is trivial, that is, no graph or every graph has it. -/
theorem definition_13_3_trivial :
    DecidedWithin edgeOracle 𝒢 0 ↔ 𝒢 = ∅ ∨ 𝒢 = Set.univ :=
  decidedWithin_zero

/-- **Definition 13.3** (p. 226). A graph property `𝒢` is evasive if and only if for each strategy
that decides whether a graph has the property there is a graph for which it asks at least
`n.choose 2` questions. -/
theorem definition_13_3 : IsEvasiveGraphProperty 𝒢 ↔
    ∀ T : DecisionTree (PotentialEdge (Fin n)) Bool, (∀ G, T.run (edgeOracle G) = true ↔ G ∈ 𝒢) →
      ∃ G : SimpleGraph (Fin n), n.choose 2 ≤ T.queries (edgeOracle G) := by
  rw [← definition_13_2_card]
  rfl

/-- **Definition 13.3** (p. 226), the second sentence, for graphs with at least two vertices: a
graph property is nonevasive if and only if some strategy decides it with at most `n.choose 2 - 1`
questions for every graph. -/
theorem definition_13_3_nonevasive (hn : 2 ≤ n) : ¬ IsEvasiveGraphProperty 𝒢 ↔
    ∃ T : DecisionTree (PotentialEdge (Fin n)) Bool, (∀ G, T.run (edgeOracle G) = true ↔ G ∈ 𝒢) ∧
      ∀ G, T.queries (edgeOracle G) ≤ n.choose 2 - 1 := by
  have := Fin.nontrivial_iff_two_le.2 hn
  have := nonempty_potentialEdge (V := Fin n)
  rw [← definition_13_2_card]
  exact not_isEvasiveProblem_iff

/-- The text before **Definition 13.3** (p. 226): `n.choose 2` questions are always sufficient. -/
theorem definition_13_3_bound (𝒢 : Set (SimpleGraph (Fin n))) :
    DecidedWithin edgeOracle 𝒢 (n.choose 2) := by
  simpa only [Nat.card_fin] using decidedWithin_edgeOracle_choose 𝒢

/-- The text before **Definition 13.3** (p. 226): to be a complete graph is an evasive property, for
at least two vertices. -/
theorem definition_13_3_complete (hn : 2 ≤ n) :
    IsEvasiveGraphProperty ({⊤} : Set (SimpleGraph (Fin n))) :=
  have := Fin.nontrivial_iff_two_le.2 hn
  isEvasiveGraphProperty_singleton ⊤

/-- **Proposition 13.9** (p. 230). Let `𝒢` be a monotone graph property such that some graph with at
least one edge has the property. Then `𝒢` is evasive if and only if the complex `Δ(𝒢)` is
evasive. -/
theorem proposition_13_9 (h : IsMonotoneGraphProperty 𝒢) (hne : ∃ G ∈ 𝒢, G ≠ ⊥) :
    IsEvasiveGraphProperty 𝒢 ↔ IsEvasive (monotoneComplex 𝒢 h) :=
  isEvasiveGraphProperty_iff_isEvasive h.isLowerSet hne

/-- **Proposition 13.9** (p. 230) for nonevasive properties: for `n ≥ 2` and a monotone graph
property `𝒢` that some graph has, `𝒢` is nonevasive if and only if `Δ(𝒢)` is nonevasive. -/
theorem proposition_13_9_nonevasive (hn : 2 ≤ n) (h : IsMonotoneGraphProperty 𝒢)
    (hne : 𝒢.Nonempty) :
    ¬ IsEvasiveGraphProperty 𝒢 ↔ IsNonevasive (monotoneComplex 𝒢 h) :=
  have := Fin.nontrivial_iff_two_le.2 hn
  not_isEvasiveGraphProperty_iff_isNonevasive h.isLowerSet hne

/-- The remaining case of **Proposition 13.9** (p. 230): the property of having no edges is evasive
for `n ≥ 2`, and its complex has no nonempty simplices. -/
theorem proposition_13_9_no_edges (hn : 2 ≤ n) :
    IsEvasiveGraphProperty ({⊥} : Set (SimpleGraph (Fin n))) ∧
      ∀ h : IsMonotoneGraphProperty ({⊥} : Set (SimpleGraph (Fin n))),
        monotoneComplex {⊥} h = ⊥ := by
  have := Fin.nontrivial_iff_two_le.2 hn
  refine ⟨isEvasiveGraphProperty_singleton ⊥, fun h => ?_⟩
  by_contra hne
  obtain ⟨G, hG, hG'⟩ := graphPropertyComplex_ne_bot_iff.1 hne
  exact hG' hG

/-- The text after **Definition 13.3** (p. 226): if a monotone graph property that some graph has is
nonevasive, then `Δ(𝒢)` is collapsible (`n ≥ 2`). -/
theorem definition_13_3_collapsible (hn : 2 ≤ n) (h : IsMonotoneGraphProperty 𝒢)
    (hne : 𝒢.Nonempty) (h𝒢 : ¬ IsEvasiveGraphProperty 𝒢) :
    Collapsible (monotoneComplex 𝒢 h) := by
  classical
  exact ((proposition_13_9_nonevasive hn h hne).1 h𝒢).collapsible

end CombinatorialAlgebraicTopology
