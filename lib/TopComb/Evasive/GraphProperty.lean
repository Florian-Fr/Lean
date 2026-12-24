module

public import TopComb.Evasive.DecisionTree
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Sym.NatCard

/-!
# Evasiveness of graph properties

D. N. Kozlov, *Combinatorial Algebraic Topology*, Sections 13.1.1 and 13.1.2, pp. 225–231.

A property of graphs with vertex set `V` is a set `𝒢` of simple graphs on `V`. The graph is not
known, and the possible questions are "is `{x, y}` an edge?".

* `TopComb.PotentialEdge V`: the two-element subsets of `V`; `TopComb.graphOfEdges S` is the graph
  with the edges in `S`, and `TopComb.edgeOracle G` is the set of the edges of `G`.
* `TopComb.IsGraphProperty 𝒢`: `𝒢` is invariant under isomorphism. `𝒢` is closed under removal of
  edges if and only if it is a lower set (`TopComb.isLowerSet_iff_deleteEdges`).
* `TopComb.graphPropertyComplex 𝒢 h`: the simplicial complex of a lower set `𝒢` of graphs, with the
  potential edges as points.
* `TopComb.IsEvasiveGraphProperty 𝒢`: in the worst case one has to ask about all potential edges.
* `TopComb.isEvasiveGraphProperty_iff_isEvasive`: the comparison with evasive complexes.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb

variable {V : Type*}

/-! ### Potential edges -/

/-- The **potential edges** of graphs with vertex set `V`: the unordered pairs of distinct
elements. -/
abbrev PotentialEdge (V : Type*) : Type _ := {e : Sym2 V // ¬ e.IsDiag}

/-- The potential edge between two different points. -/
def potentialEdge {x y : V} (h : x ≠ y) : PotentialEdge V :=
  ⟨s(x, y), by simpa using h⟩

theorem natCard_potentialEdge [Finite V] : Nat.card (PotentialEdge V) = (Nat.card V).choose 2 := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Sym2.card_subtype_not_diag]

/-- The set of the edges of `G`, as a set of potential edges. It contains the information that the
questions "is `e` an edge of `G`?" give. -/
def edgeOracle (G : SimpleGraph V) : Set (PotentialEdge V) :=
  {e | e.1 ∈ G.edgeSet}

@[simp]
theorem mem_edgeOracle {G : SimpleGraph V} {e : PotentialEdge V} :
    e ∈ edgeOracle G ↔ e.1 ∈ G.edgeSet := Iff.rfl

theorem potentialEdge_mem_edgeOracle {G : SimpleGraph V} {x y : V} (h : x ≠ y) :
    potentialEdge h ∈ edgeOracle G ↔ G.Adj x y := Iff.rfl

/-- The graph with the edges in `S`. -/
def graphOfEdges (S : Set (PotentialEdge V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Subtype.val '' S)

theorem edgeSet_graphOfEdges (S : Set (PotentialEdge V)) :
    (graphOfEdges S).edgeSet = Subtype.val '' S := by
  rw [graphOfEdges, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  rintro _ ⟨e, -, rfl⟩ he
  exact e.2 he

@[simp]
theorem edgeOracle_graphOfEdges (S : Set (PotentialEdge V)) : edgeOracle (graphOfEdges S) = S := by
  ext e
  rw [mem_edgeOracle, edgeSet_graphOfEdges, Subtype.val_injective.mem_set_image]

theorem edgeOracle_injective : Function.Injective (edgeOracle (V := V)) := by
  refine fun G H h => SimpleGraph.edgeSet_injective (Set.ext fun e => ?_)
  by_cases he : e.IsDiag
  · exact iff_of_false (fun h => G.not_isDiag_of_mem_edgeSet h he)
      fun h => H.not_isDiag_of_mem_edgeSet h he
  · exact Set.ext_iff.1 h ⟨e, he⟩

@[simp]
theorem graphOfEdges_edgeOracle (G : SimpleGraph V) : graphOfEdges (edgeOracle G) = G :=
  edgeOracle_injective (edgeOracle_graphOfEdges _)

theorem graphOfEdges_mono {S T : Set (PotentialEdge V)} (h : S ⊆ T) :
    graphOfEdges S ≤ graphOfEdges T := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet, edgeSet_graphOfEdges, edgeSet_graphOfEdges]
  exact Set.image_mono h

@[simp]
theorem graphOfEdges_empty : graphOfEdges (∅ : Set (PotentialEdge V)) = ⊥ := by
  rw [← SimpleGraph.edgeSet_eq_empty, edgeSet_graphOfEdges, Set.image_empty]

/-- The graphs on a finite set `V` correspond to the finite sets of potential edges. -/
theorem graphOfEdges_coe_surjective [Finite V] :
    Function.Surjective fun S : Finset (PotentialEdge V) =>
      graphOfEdges (S : Set (PotentialEdge V)) := by
  intro G
  have hfin : (edgeOracle G).Finite := Set.toFinite _
  exact ⟨hfin.toFinset, by simp⟩

/-! ### Graph properties -/

/-- A **graph property** for graphs with vertex set `V`: a set of graphs that contains with a graph
all isomorphic graphs. -/
def IsGraphProperty (𝒢 : Set (SimpleGraph V)) : Prop :=
  ∀ ⦃G H : SimpleGraph V⦄, Nonempty (G ≃g H) → G ∈ 𝒢 → H ∈ 𝒢

/-- A set of graphs is a graph property if and only if it is invariant under the permutations of the
vertices. -/
theorem isGraphProperty_iff_perm {𝒢 : Set (SimpleGraph V)} :
    IsGraphProperty 𝒢 ↔ ∀ σ : Equiv.Perm V, ∀ G ∈ 𝒢, G.map σ.toEmbedding ∈ 𝒢 := by
  constructor
  · exact fun h σ G hG => h ⟨SimpleGraph.Iso.map σ G⟩ hG
  · rintro h G H ⟨e⟩ hG
    convert h e.toEquiv G hG
    ext x y
    rw [SimpleGraph.map_adj]
    constructor
    · intro hxy
      exact ⟨e.symm x, e.symm y, e.symm.map_adj_iff.2 hxy, e.apply_symm_apply x,
        e.apply_symm_apply y⟩
    · rintro ⟨x, y, hxy, rfl, rfl⟩
      exact e.map_adj_iff.2 hxy

/-- For graphs with finitely many vertices, a set of graphs is closed under the removal of one edge
if and only if it contains with a graph all its subgraphs with the same vertices. -/
theorem isLowerSet_iff_deleteEdges [Finite V] {𝒢 : Set (SimpleGraph V)} :
    IsLowerSet 𝒢 ↔ ∀ G ∈ 𝒢, ∀ e ∈ G.edgeSet, G.deleteEdges {e} ∈ 𝒢 := by
  constructor
  · exact fun h G hG e _ => h (G.deleteEdges_le {e}) hG
  · intro h G H hHG hG
    induction hn : (G.edgeSet \ H.edgeSet).ncard using Nat.strong_induction_on generalizing G with
    | _ n ih =>
      by_cases hne : (G.edgeSet \ H.edgeSet).Nonempty
      · obtain ⟨e, he⟩ := hne
        refine ih _ (hn ▸ Set.ncard_lt_ncard ?_ (Set.toFinite _)) ?_ (h G hG e he.1) rfl
        · rw [← SimpleGraph.edgeSet_subset_edgeSet, SimpleGraph.edgeSet_deleteEdges]
          exact fun f hf => ⟨SimpleGraph.edgeSet_mono hHG hf, fun hfe => he.2 (hfe ▸ hf)⟩
        · rw [SimpleGraph.edgeSet_deleteEdges]
          exact ⟨fun f hf => ⟨hf.1.1, hf.2⟩, fun hle => (hle he).1.2 rfl⟩
      · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty,
          SimpleGraph.edgeSet_subset_edgeSet] at hne
        rwa [le_antisymm hHG hne]

/-- The **complex of a monotone graph property** `𝒢`: its points are the potential edges, and a
nonempty set of potential edges is a simplex if the graph with these edges belongs to `𝒢`. -/
def graphPropertyComplex (𝒢 : Set (SimpleGraph V)) (h : IsLowerSet 𝒢) :
    PreAbstractSimplicialComplex (PotentialEdge V) where
  faces := {S | S.Nonempty ∧ graphOfEdges (S : Set _) ∈ 𝒢}
  isRelLowerSet_faces := fun _ hS =>
    ⟨hS.1, fun _ hTS hT => ⟨hT, h (graphOfEdges_mono (Finset.coe_subset.2 hTS)) hS.2⟩⟩

section Complex

variable {𝒢 : Set (SimpleGraph V)} {h : IsLowerSet 𝒢}

@[simp]
theorem mem_graphPropertyComplex {S : Finset (PotentialEdge V)} :
    S ∈ graphPropertyComplex 𝒢 h ↔ S.Nonempty ∧ graphOfEdges (S : Set _) ∈ 𝒢 := Iff.rfl

theorem simplexFamily_graphPropertyComplex (hne : 𝒢.Nonempty) :
    simplexFamily (graphPropertyComplex 𝒢 h) =
      {S : Finset (PotentialEdge V) | graphOfEdges (S : Set _) ∈ 𝒢} := by
  obtain ⟨G, hG⟩ := hne
  refine Set.ext fun S => ?_
  rw [mem_simplexFamily, mem_graphPropertyComplex]
  constructor
  · rintro (rfl | hS)
    · change graphOfEdges ((∅ : Finset (PotentialEdge V)) : Set _) ∈ 𝒢
      rw [Finset.coe_empty, graphOfEdges_empty]
      exact h bot_le hG
    · exact hS.2
  · exact fun hS => S.eq_empty_or_nonempty.imp_right fun hne => ⟨hne, hS⟩

/-- The complex of `𝒢` has a simplex if and only if some graph in `𝒢` has an edge. -/
theorem graphPropertyComplex_ne_bot_iff [Finite V] :
    graphPropertyComplex 𝒢 h ≠ ⊥ ↔ ∃ G ∈ 𝒢, G ≠ ⊥ := by
  constructor
  · intro hne
    by_contra! hG
    refine hne (eq_bot_iff.2 fun S hS => ?_)
    obtain ⟨e, he⟩ := hS.1
    have h₁ := congrArg edgeOracle (hG _ hS.2)
    rw [edgeOracle_graphOfEdges, ← graphOfEdges_empty, edgeOracle_graphOfEdges] at h₁
    exact ((h₁ ▸ Finset.mem_coe.2 he : e ∈ (∅ : Set (PotentialEdge V)))).elim
  · rintro ⟨G, hG, hne⟩ hbot
    obtain ⟨S, rfl⟩ := graphOfEdges_coe_surjective G
    have hS : S ∈ graphPropertyComplex 𝒢 h := by
      refine ⟨Finset.nonempty_iff_ne_empty.2 ?_, hG⟩
      rintro rfl
      exact hne (by simp)
    rw [hbot] at hS
    exact hS

end Complex

/-! ### Evasive graph properties -/

/-- **Evasive graph properties**: every strategy that decides by questions "is `{x, y}` an edge of
`G`?" whether a graph `G` with vertex set `V` belongs to `𝒢` has to ask, in the worst case, about
all potential edges. -/
abbrev IsEvasiveGraphProperty (𝒢 : Set (SimpleGraph V)) : Prop :=
  IsEvasiveProblem edgeOracle 𝒢

section Evasive

variable [Finite V] {𝒢 : Set (SimpleGraph V)} {k : ℕ}

theorem decidedWithin_edgeOracle_iff : DecidedWithin edgeOracle 𝒢 k ↔
    DecidedWithin askFinset {S : Finset (PotentialEdge V) | graphOfEdges (S : Set _) ∈ 𝒢} k := by
  rw [← decidedWithin_preimage_iff graphOfEdges_coe_surjective]
  refine iff_of_eq (congrArg₂ (fun a b => DecidedWithin a b k) (funext fun S => ?_) rfl)
  exact edgeOracle_graphOfEdges _

theorem isEvasiveGraphProperty_iff_family : IsEvasiveGraphProperty 𝒢 ↔
    IsEvasiveFamily {S : Finset (PotentialEdge V) | graphOfEdges (S : Set _) ∈ 𝒢} := by
  rw [IsEvasiveGraphProperty, isEvasiveProblem_iff_forall_lt, IsEvasiveFamily,
    isEvasiveProblem_iff_forall_lt]
  simp only [decidedWithin_edgeOracle_iff]

/-- It is always sufficient to ask about all potential edges. -/
theorem decidedWithin_edgeOracle_choose (𝒢 : Set (SimpleGraph V)) :
    DecidedWithin edgeOracle 𝒢 ((Nat.card V).choose 2) := by
  classical
  rw [← natCard_potentialEdge, decidedWithin_edgeOracle_iff]
  exact decidedWithin_natCard _

/-- **Evasive graph properties and evasive complexes.** Let `𝒢` be closed under the removal of edges
and contain a graph with at least one edge. Then `𝒢` is evasive if and only if its complex is. -/
theorem isEvasiveGraphProperty_iff_isEvasive (h : IsLowerSet 𝒢) (hne : ∃ G ∈ 𝒢, G ≠ ⊥) :
    IsEvasiveGraphProperty 𝒢 ↔ IsEvasive (graphPropertyComplex 𝒢 h) := by
  classical
  rw [isEvasive_iff_isEvasiveFamily (graphPropertyComplex_ne_bot_iff.2 hne),
    isEvasiveGraphProperty_iff_family,
    simplexFamily_graphPropertyComplex (hne.imp fun _ hG => hG.1)]

omit [Finite V] in
theorem nonempty_potentialEdge [Nontrivial V] : Nonempty (PotentialEdge V) :=
  let ⟨_, _, h⟩ := exists_pair_ne V
  ⟨potentialEdge h⟩

/-- For at least two vertices: the family of graphs `𝒢`, closed under the removal of edges and not
empty, is not evasive if and only if its complex is nonevasive. -/
theorem not_isEvasiveGraphProperty_iff_isNonevasive [Nontrivial V] (h : IsLowerSet 𝒢)
    (hne : 𝒢.Nonempty) :
    ¬ IsEvasiveGraphProperty 𝒢 ↔ IsNonevasive (graphPropertyComplex 𝒢 h) := by
  classical
  have := nonempty_potentialEdge (V := V)
  rw [isEvasiveGraphProperty_iff_family, ← simplexFamily_graphPropertyComplex (h := h) hne,
    isEvasiveFamily_simplexFamily_iff, not_not]

/-- A set of graphs is decided without questions if and only if it is empty or contains all
graphs. In particular it is not evasive if there are at least two vertices. -/
theorem not_isEvasiveGraphProperty_of_trivial [Nontrivial V] (h : 𝒢 = ∅ ∨ 𝒢 = Set.univ) :
    ¬ IsEvasiveGraphProperty 𝒢 := by
  have := nonempty_potentialEdge (V := V)
  exact (decidedWithin_zero.2 h).not_isEvasiveProblem Nat.card_pos

/-- If there are at least two vertices, a property of exactly one graph is evasive: this holds for
the complete graph, and for the graph without edges. -/
theorem isEvasiveGraphProperty_singleton [Nontrivial V] (G : SimpleGraph V) :
    IsEvasiveGraphProperty {G} := by
  classical
  have := nonempty_potentialEdge (V := V)
  rw [isEvasiveGraphProperty_iff_family]
  obtain ⟨S, rfl⟩ := graphOfEdges_coe_surjective G
  have e : {T : Finset (PotentialEdge V) | graphOfEdges (T : Set _) ∈
      ({graphOfEdges (S : Set _)} : Set (SimpleGraph V))} =
        (({S} : Finset (Finset (PotentialEdge V))) : Set _) := by
    refine Set.ext fun T => ?_
    rw [Finset.coe_singleton, Set.mem_singleton_iff]
    refine ⟨fun hT => ?_, fun hT => hT ▸ rfl⟩
    have h₁ := congrArg edgeOracle (Set.mem_singleton_iff.1 hT)
    rwa [edgeOracle_graphOfEdges, edgeOracle_graphOfEdges, Finset.coe_inj] at h₁
  rw [e]
  by_contra hS
  have := sum_neg_one_pow_card_eq_zero_of_not_isEvasiveFamily hS
  simp at this

end Evasive

end TopComb
