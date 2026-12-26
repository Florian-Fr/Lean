module

public import TopComb.GraphComplexes.EdgeSplitting

/-!
# Acyclic matchings on families of graphs

Let `𝒢` be a set of graphs on the finite vertex set `V`. `TopComb.GraphComplexes.HasCriticalGraphs
𝒢 m β` means that there is an acyclic matching of the graphs in `𝒢`, ordered by inclusion of the
edge sets, such that `β` graphs are critical and all of them have `m` edges. The graph without edges
is one of the graphs in `𝒢`, unlike in the poset of the faces of a simplicial complex.

* `TopComb.GraphComplexes.HasCriticalGraphs.transfer`: bijections of the vertices.
* `TopComb.GraphComplexes.HasCriticalGraphs.hasSphereMatching`: the complex of a monotone graph
  property with such a matching has an acyclic matching with one critical vertex and `β` critical
  faces of dimension `m - 1`.
* `TopComb.GraphComplexes.HasCriticalGraphs.nonempty_homotopyEquiv`: so it is homotopy equivalent to
  a wedge of `β` spheres of dimension `m - 1`.
-/

@[expose] public section

open PreAbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.GraphComplexes

universe u

variable {V W : Type u}

/-- The edge sets of the graphs in `𝒢`. -/
def edgeSets (𝒢 : Set (SimpleGraph V)) : Set (Finset (PotentialEdge V)) :=
  {σ | graphOfEdges (σ : Set (PotentialEdge V)) ∈ 𝒢}

@[simp]
theorem mem_edgeSets {𝒢 : Set (SimpleGraph V)} {σ : Finset (PotentialEdge V)} :
    σ ∈ edgeSets 𝒢 ↔ graphOfEdges (σ : Set (PotentialEdge V)) ∈ 𝒢 := Iff.rfl

/-- There is an acyclic matching on the graphs in `𝒢` whose critical graphs are `β` graphs with `m`
edges. -/
def HasCriticalGraphs (𝒢 : Set (SimpleGraph V)) (m β : ℕ) : Prop :=
  ∃ C : Finset (Finset (PotentialEdge V)),
    HasCriticalSets (edgeSets 𝒢) (C : Set (Finset (PotentialEdge V))) ∧
      (∀ σ ∈ C, σ ∈ edgeSets 𝒢 ∧ σ.card = m) ∧ C.card = β

/-- The edge sets after renaming the vertices. -/
theorem image_edgeSets [DecidableEq (PotentialEdge W)] (e : V ≃ W) {𝒢 : Set (SimpleGraph V)}
    {ℋ : Set (SimpleGraph W)} (h : ∀ G, G.map e.toEmbedding ∈ ℋ ↔ G ∈ 𝒢) :
    (fun τ => ∅ ∪ τ.map (potentialEdgeEquiv e).toEmbedding) '' edgeSets 𝒢 = edgeSets ℋ := by
  have key : ∀ τ : Finset (PotentialEdge V),
      ∅ ∪ τ.map (potentialEdgeEquiv e).toEmbedding ∈ edgeSets ℋ ↔ τ ∈ edgeSets 𝒢 := fun τ => by
    rw [mem_edgeSets, mem_edgeSets, Finset.empty_union, Finset.coe_map]
    change graphOfEdges (potentialEdgeEquiv e '' (τ : Set (PotentialEdge V))) ∈ ℋ ↔ _
    rw [graphOfEdges_image, h]
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact (key τ).2 hτ
  · intro hσ
    have h : ∅ ∪ (σ.map (potentialEdgeEquiv e).symm.toEmbedding).map
        (potentialEdgeEquiv e).toEmbedding = σ := by
      ext x
      simp
    refine ⟨σ.map (potentialEdgeEquiv e).symm.toEmbedding, (key _).1 ?_, h⟩
    rwa [h]

namespace HasCriticalGraphs

variable {𝒢 : Set (SimpleGraph V)} {ℋ : Set (SimpleGraph W)} {m β : ℕ}

/-- **Renaming the vertices.** -/
theorem transfer (h : HasCriticalGraphs 𝒢 m β) (e : V ≃ W)
    (h𝒢 : ∀ G, G.map e.toEmbedding ∈ ℋ ↔ G ∈ 𝒢) : HasCriticalGraphs ℋ m β := by
  classical
  obtain ⟨C, hC, hC', hcard⟩ := h
  let f := (potentialEdgeEquiv e).toEmbedding
  have hinj : Function.Injective fun τ : Finset (PotentialEdge V) => ∅ ∪ τ.map f :=
    fun τ τ' h => by simpa using h
  refine ⟨C.image fun τ => ∅ ∪ τ.map f, ?_, fun σ hσ => ?_, ?_⟩
  · rw [Finset.coe_image, ← image_edgeSets e h𝒢]
    exact hC.image f ∅ fun _ => Finset.notMem_empty _
  · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hσ
    refine ⟨image_edgeSets e h𝒢 ▸ ⟨τ, (hC' τ hτ).1, rfl⟩, ?_⟩
    rw [Finset.empty_union, Finset.card_map, (hC' τ hτ).2]
  · rw [Finset.card_image_of_injective _ hinj, hcard]

/-- For graph properties it is sufficient to consider one set of vertices of each cardinality. -/
theorem transfer_of_iso (h : HasCriticalGraphs 𝒢 m β) (e : V ≃ W)
    (h𝒢 : ∀ (G : SimpleGraph V) (H : SimpleGraph W), Nonempty (G ≃g H) → (H ∈ ℋ ↔ G ∈ 𝒢)) :
    HasCriticalGraphs ℋ m β :=
  h.transfer e fun G => h𝒢 G _ ⟨SimpleGraph.Iso.map e G⟩

/-- The acyclic matching on the faces of the complex of a monotone property. -/
theorem hasSphereMatching {d : ℕ} (h : HasCriticalGraphs 𝒢 (d + 1) β) (h𝒢 : IsLowerSet 𝒢)
    (hne : 𝒢.Nonempty) : HasSphereMatching (graphPropertyComplex 𝒢 h𝒢) d β := by
  obtain ⟨C, hC, hC', hcard⟩ := h
  refine (hC.congr (fun σ => ?_) fun _ _ => Iff.rfl).hasSphereMatching
    (fun σ hσ => ⟨⟨Finset.card_pos.1 (by rw [(hC' σ hσ).2]; omega), (hC' σ hσ).1⟩, (hC' σ hσ).2⟩)
    hcard
  change σ = ∅ ∨ σ ∈ _ ↔ graphOfEdges (σ : Set (PotentialEdge V)) ∈ 𝒢
  constructor
  · rintro (rfl | h)
    · obtain ⟨G, hG⟩ := hne
      rw [Finset.coe_empty, graphOfEdges_empty]
      exact h𝒢 bot_le hG
    · exact h.2
  · exact fun h => σ.eq_empty_or_nonempty.imp id fun hσ => ⟨hσ, h⟩

/-- **The homotopy type of the complex of a graph property** with an acyclic matching whose
critical graphs have the same number of edges. -/
theorem nonempty_homotopyEquiv {V : Type} [Finite V] {𝒢 : Set (SimpleGraph V)} {d : ℕ}
    (h : HasCriticalGraphs 𝒢 (d + 1) β) (h𝒢 : IsLowerSet 𝒢) (hne : 𝒢.Nonempty) :
    Nonempty (Nerve.Poly (graphPropertyComplex 𝒢 h𝒢) ≃ₕ TopCat.sphereBouquet β d) :=
  (h.hasSphereMatching h𝒢 hne).nonempty_homotopyEquiv_sphereBouquet (Set.toFinite _)

end HasCriticalGraphs

end TopComb.GraphComplexes
