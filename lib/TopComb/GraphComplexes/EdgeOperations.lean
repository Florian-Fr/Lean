module

public import TopComb.Evasive.EdgeAction
public import TopComb.GraphComplexes.AlexanderDuality
public import TopComb.GraphComplexes.EdgeSplitting

/-!
# Links, deletions and duals of the complex of a graph property

Let `𝒢` be a monotone graph property, that is, a set of graphs on `V` that contains with a graph all
its subgraphs, and let `TopComb.graphPropertyComplex 𝒢 h` be its complex, whose points are the
potential edges.

* `TopComb.GraphComplexes.deletion_graphPropertyComplex`,
  `TopComb.GraphComplexes.link_graphPropertyComplex`: the deletion and the link of an edge `e` are
  the complexes of the graphs in `𝒢` without `e`, and of the graphs `G` without `e` such that
  `G ∪ e` belongs to `𝒢`.
* `TopComb.GraphComplexes.dualProperty 𝒢`: the graphs whose complement does not belong to `𝒢`. This
  is a monotone property (`isLowerSet_dualProperty`), a graph property if `𝒢` is one
  (`isGraphProperty_dualProperty`), and its dual is `𝒢` (`dualProperty_dualProperty`).
* `TopComb.GraphComplexes.alexanderDual_graphPropertyComplex`: its complex is the Alexander dual.
* `TopComb.GraphComplexes.nonempty_redCohom_dualProperty_equiv`,
  `TopComb.GraphComplexes.finrank_redHom_dualProperty`: **Alexander duality for graph properties.**
  For `n` vertices and `i + d + 3 = n (n - 1) / 2`, the reduced homology of the complex of `𝒢` in
  degree `i` is the reduced cohomology of the complex of the dual property in degree `d`.

The action of the permutations of the vertices on the complex is in `TopComb.Evasive.EdgeAction`.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.GraphComplexes

variable {V : Type*} {𝒢 : Set (SimpleGraph V)}

/-! ### Union and complement of sets of potential edges -/

theorem mem_edgeSet_graphOfEdges {S : Set (PotentialEdge V)} {e : PotentialEdge V} :
    e.1 ∈ (graphOfEdges S).edgeSet ↔ e ∈ S := by
  rw [← mem_edgeOracle, edgeOracle_graphOfEdges]

theorem graphOfEdges_union (S T : Set (PotentialEdge V)) :
    graphOfEdges (S ∪ T) = graphOfEdges S ⊔ graphOfEdges T :=
  edgeOracle_injective (by
    ext e
    rw [mem_edgeOracle, mem_edgeOracle, SimpleGraph.edgeSet_sup, Set.mem_union,
      mem_edgeSet_graphOfEdges, mem_edgeSet_graphOfEdges, mem_edgeSet_graphOfEdges]
    exact Iff.rfl)

theorem graphOfEdges_compl (S : Set (PotentialEdge V)) :
    graphOfEdges Sᶜ = (graphOfEdges S)ᶜ := by
  ext x y
  rw [SimpleGraph.compl_adj, graphOfEdges_adj, graphOfEdges_adj]
  constructor
  · exact fun ⟨h, hS⟩ => ⟨h, fun ⟨_, h'⟩ => hS h'⟩
  · exact fun ⟨h, hS⟩ => ⟨h, fun h' => hS ⟨h, h'⟩⟩

/-! ### Links and deletions -/

/-- The graphs in `𝒢` without the edge `e`. -/
def deletionProperty (𝒢 : Set (SimpleGraph V)) (e : PotentialEdge V) : Set (SimpleGraph V) :=
  {G | G ∈ 𝒢 ∧ e.1 ∉ G.edgeSet}

/-- The graphs without the edge `e` that belong to `𝒢` after `e` is added. -/
def linkProperty (𝒢 : Set (SimpleGraph V)) (e : PotentialEdge V) : Set (SimpleGraph V) :=
  {G | e.1 ∉ G.edgeSet ∧ G ⊔ graphOfEdges {e} ∈ 𝒢}

theorem mem_deletionProperty {e : PotentialEdge V} {G : SimpleGraph V} :
    G ∈ deletionProperty 𝒢 e ↔ G ∈ 𝒢 ∧ e.1 ∉ G.edgeSet := Iff.rfl

theorem mem_linkProperty {e : PotentialEdge V} {G : SimpleGraph V} :
    G ∈ linkProperty 𝒢 e ↔ e.1 ∉ G.edgeSet ∧ G ⊔ graphOfEdges {e} ∈ 𝒢 := Iff.rfl

theorem isLowerSet_deletionProperty (h : IsLowerSet 𝒢) (e : PotentialEdge V) :
    IsLowerSet (deletionProperty 𝒢 e) :=
  fun _ _ hle hG => ⟨h hle hG.1, fun he => hG.2 (SimpleGraph.edgeSet_mono hle he)⟩

theorem isLowerSet_linkProperty (h : IsLowerSet 𝒢) (e : PotentialEdge V) :
    IsLowerSet (linkProperty 𝒢 e) :=
  fun _ _ hle hG => ⟨fun he => hG.1 (SimpleGraph.edgeSet_mono hle he),
    h (sup_le_sup_right hle _) hG.2⟩

/-- **The deletion of an edge** `e` in the complex of `𝒢` is the complex of the graphs in `𝒢`
without `e`. -/
theorem deletion_graphPropertyComplex (h : IsLowerSet 𝒢) (e : PotentialEdge V) :
    deletion (graphPropertyComplex 𝒢 h) {e} =
      graphPropertyComplex (deletionProperty 𝒢 e) (isLowerSet_deletionProperty h e) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_deletion, mem_graphPropertyComplex, mem_graphPropertyComplex, and_assoc,
    Finset.singleton_subset_iff, mem_deletionProperty, mem_edgeSet_graphOfEdges,
    Finset.mem_coe]

/-- **The link of an edge** `e` in the complex of `𝒢` is the complex of the graphs without `e` that
belong to `𝒢` after `e` is added. -/
theorem link_graphPropertyComplex [DecidableEq (PotentialEdge V)] (h : IsLowerSet 𝒢)
    (e : PotentialEdge V) :
    link (graphPropertyComplex 𝒢 h) {e} =
      graphPropertyComplex (linkProperty 𝒢 e) (isLowerSet_linkProperty h e) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_link_nonempty, mem_graphPropertyComplex, mem_graphPropertyComplex, mem_linkProperty,
    mem_edgeSet_graphOfEdges, Finset.mem_coe, Finset.disjoint_singleton_right,
    Finset.coe_union, graphOfEdges_union, Finset.coe_singleton]
  exact and_congr_right fun hσ => and_congr_right fun _ =>
    and_iff_right (hσ.mono Finset.subset_union_left)

/-! ### The dual property -/

/-- The **dual** of a set `𝒢` of graphs: the graphs whose complement does not belong to `𝒢`. -/
def dualProperty (𝒢 : Set (SimpleGraph V)) : Set (SimpleGraph V) := {G | Gᶜ ∉ 𝒢}

theorem mem_dualProperty {G : SimpleGraph V} : G ∈ dualProperty 𝒢 ↔ Gᶜ ∉ 𝒢 := Iff.rfl

@[simp]
theorem dualProperty_dualProperty (𝒢 : Set (SimpleGraph V)) :
    dualProperty (dualProperty 𝒢) = 𝒢 := by
  ext G
  rw [mem_dualProperty, mem_dualProperty, compl_compl, not_not]

theorem isLowerSet_dualProperty (h : IsLowerSet 𝒢) : IsLowerSet (dualProperty 𝒢) :=
  fun _ _ hle hG hG' => hG (h (compl_le_compl hle) hG')

theorem isGraphProperty_dualProperty (h : IsGraphProperty 𝒢) :
    IsGraphProperty (dualProperty 𝒢) := by
  rintro G H ⟨e⟩ hG hH
  refine hG (h ⟨⟨e.symm.toEquiv, fun {x y} => ?_⟩⟩ hH)
  rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj]
  exact and_congr (not_congr e.symm.injective.eq_iff) (not_congr e.symm.map_adj_iff)

/-- **The Alexander dual** of the complex of a monotone property is the complex of the dual
property. -/
theorem alexanderDual_graphPropertyComplex [Finite V] (h : IsLowerSet 𝒢) (hne : 𝒢.Nonempty) :
    (graphPropertyComplex 𝒢 h).alexanderDual =
      graphPropertyComplex (dualProperty 𝒢) (isLowerSet_dualProperty h) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_alexanderDual_iff, mem_graphPropertyComplex, mem_dualProperty, ← graphOfEdges_compl]
  refine and_congr_right fun _ => not_congr ?_
  rw [mem_faceIdeal_iff]
  constructor
  · intro hS
    rcases (σ : Set (PotentialEdge V))ᶜ.eq_empty_or_nonempty with h0 | h0
    · obtain ⟨G, hG⟩ := hne
      rw [h0, graphOfEdges_empty]
      exact h bot_le hG
    · have hfin : (σ : Set (PotentialEdge V))ᶜ.Finite := Set.toFinite _
      have := (hS (σ := hfin.toFinset) (hfin.toFinset_nonempty.2 h0) (by simp)).2
      rwa [hfin.coe_toFinset] at this
  · exact fun hS τ hτ hτσ => ⟨hτ, h (graphOfEdges_mono hτσ) hS⟩

section Homology

open SetChain

variable [Finite V] [LinearOrder (PotentialEdge V)]

omit [Finite V] [LinearOrder (PotentialEdge V)] in
/-- The complex of a property that does not contain the complete graph is not a full simplex. -/
theorem univ_notMem_graphPropertyComplex [Fintype (PotentialEdge V)] (h : IsLowerSet 𝒢)
    (hT : ⊤ ∉ 𝒢) : Finset.univ ∉ graphPropertyComplex 𝒢 h := by
  intro hS
  refine hT ?_
  have h1 := hS.2
  rwa [Finset.coe_univ, ← Set.compl_empty, graphOfEdges_compl, graphOfEdges_empty,
    compl_bot] at h1

/-- **Alexander duality for graph properties.** Let `𝒢` be a nonempty monotone property of graphs
with `n ≥ 2` vertices that does not contain the complete graph, and `i + d + 3 = n (n - 1) / 2`.
Then the reduced cohomology of the complex of the dual property in degree `d` is the reduced
homology of the complex of `𝒢` in degree `i`, over every commutative ring. -/
theorem nonempty_redCohom_dualProperty_equiv (R : Type*) [CommRing R] (h : IsLowerSet 𝒢)
    (hne : 𝒢.Nonempty) (hT : ⊤ ∉ 𝒢) {i d : ℕ} (hid : i + d + 3 = (Nat.card V).choose 2) :
    Nonempty (RedCohom R
      (augFaces (graphPropertyComplex (dualProperty 𝒢) (isLowerSet_dualProperty h))) d ≃ₗ[R]
        RedHom R (augFaces (graphPropertyComplex 𝒢 h)) i) := by
  have := Fintype.ofFinite (PotentialEdge V)
  rw [← natCard_potentialEdge, Nat.card_eq_fintype_card] at hid
  have : Nonempty (PotentialEdge V) := Fintype.card_pos_iff.1 (by omega)
  rw [← alexanderDual_graphPropertyComplex h hne]
  exact nonempty_alexanderDuality R (univ_notMem_graphPropertyComplex h hT) hid

/-- **Alexander duality for graph properties over a field**: the reduced homology of the complex of
`𝒢` in degree `i` and of the complex of the dual property in degree `d` have the same dimension if
`i + d + 3 = n (n - 1) / 2`. -/
theorem finrank_redHom_dualProperty (k : Type*) [Field k] (h : IsLowerSet 𝒢) (hne : 𝒢.Nonempty)
    (hT : ⊤ ∉ 𝒢) {i d : ℕ} (hid : i + d + 3 = (Nat.card V).choose 2) :
    Module.finrank k (RedHom k
      (augFaces (graphPropertyComplex (dualProperty 𝒢) (isLowerSet_dualProperty h))) d) =
        Module.finrank k (RedHom k (augFaces (graphPropertyComplex 𝒢 h)) i) := by
  have := Fintype.ofFinite (PotentialEdge V)
  rw [← natCard_potentialEdge, Nat.card_eq_fintype_card] at hid
  have : Nonempty (PotentialEdge V) := Fintype.card_pos_iff.1 (by omega)
  rw [← alexanderDual_graphPropertyComplex h hne]
  exact (finrank_redHom_alexanderDual k (univ_notMem_graphPropertyComplex h hT) hid).symm

end Homology

end TopComb.GraphComplexes
