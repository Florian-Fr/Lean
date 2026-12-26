module

public import TopComb.EvasiveProperties.Overview

/-!
# Section 2: the evasiveness conjecture for six vertices and for bipartite graphs

A. Björner, *Topological methods*, Section 2, p. 1823, the paragraph after the proof of Theorem 2.1.

The conjecture says that every monotone graph property that is not trivial is evasive. It is proved
for six vertices by J. Kahn, M. Saks and D. Sturtevant (1984). With Theorem 2.1 this covers all
numbers of vertices up to nine, so that ten is the smallest number for which the chapter calls the
conjecture open. For bipartite graphs it is a theorem of A. C.-C. Yao (1988).

Graph properties are as in `TopologicalMethods.Section2.EvasiveGraphProperties`. For bipartite
graphs the two classes `A` and `B` are given: `BipartiteGraph A B` consists of the graphs on `A ⊕ B`
without edges inside the classes. A property of such graphs is a set `𝒢` that contains with a graph
all graphs isomorphic to it by an isomorphism that preserves `A` and `B`
(`section_2_bipartite_property`), and it is monotone if it is a lower set
(`section_2_bipartite_monotone`). The property is evasive (`IsEvasiveBipartiteGraphProperty 𝒢`) if
every strategy that decides by questions "is `{a, b}` an edge?", for `a` in `A` and `b` in `B`,
whether a graph belongs to `𝒢` has to ask about all pairs in the worst case.
-/

public section

open TopComb TopComb.EvasiveProperties

namespace TopologicalMethods

/-! ### At most nine vertices -/

section Graphs

variable {V : Type*} {𝒢 : Set (SimpleGraph V)}

/-- **Section 2, six vertices** (p. 1823; J. Kahn, M. Saks, D. Sturtevant): every monotone property
of graphs with six vertices that is not trivial is evasive. -/
theorem section_2_six_vertices (hV : Nat.card V = 6) (h𝒢 : IsGraphProperty 𝒢) (h : IsLowerSet 𝒢)
    (hne : 𝒢 ≠ ∅) (huniv : 𝒢 ≠ Set.univ) : IsEvasiveGraphProperty 𝒢 :=
  isEvasiveGraphProperty_of_card_eq_six hV h𝒢 h (Set.nonempty_iff_ne_empty.2 hne) huniv

/-- **Section 2, the range of the conjecture** (p. 1823): every monotone property of graphs with at
most nine vertices that is not trivial is evasive. -/
theorem section_2_at_most_nine_vertices [Finite V] (hV : Nat.card V ≤ 9) (h𝒢 : IsGraphProperty 𝒢)
    (h : IsLowerSet 𝒢) (hne : 𝒢 ≠ ∅) (huniv : 𝒢 ≠ Set.univ) : IsEvasiveGraphProperty 𝒢 :=
  isEvasiveGraphProperty_of_card_le_nine hV h𝒢 h (Set.nonempty_iff_ne_empty.2 hne) huniv

end Graphs

/-! ### Bipartite graphs -/

section Bipartite

variable {A B : Type*} {𝒢 : Set (BipartiteGraph A B)}

/-- **Section 2, properties of bipartite graphs** (p. 1823): a set of bipartite graphs with the
classes `A` and `B` is invariant under the isomorphisms that preserve the classes if and only if it
is invariant under all pairs of permutations of `A` and of `B`. The graphs are written as sets of
pairs. -/
theorem section_2_bipartite_property :
    IsBipartiteGraphProperty 𝒢 ↔ ∀ (σ : Equiv.Perm A) (τ : Equiv.Perm B), ∀ S : Set (A × B),
      BipartiteGraph.ofPairs S ∈ 𝒢 →
        BipartiteGraph.ofPairs ((fun x => (σ x.1, τ x.2)) '' S) ∈ 𝒢 :=
  isBipartiteGraphProperty_iff_perm

/-- **Section 2, monotone properties of bipartite graphs** (p. 1823): for finite classes `A` and
`B`, a set of bipartite graphs is a lower set if and only if it is preserved under the deletion of
an edge. The graphs are written as sets of pairs. -/
theorem section_2_bipartite_monotone [Finite A] [Finite B] :
    IsLowerSet 𝒢 ↔ ∀ S : Set (A × B), BipartiteGraph.ofPairs S ∈ 𝒢 → ∀ x ∈ S,
      BipartiteGraph.ofPairs (S \ {x}) ∈ 𝒢 := by
  constructor
  · exact fun h S hS x _ => h (BipartiteGraph.le_iff.2 Set.sdiff_subset) hS
  · intro h G H hHG hG
    have key : ∀ F : Set (A × B), BipartiteGraph.ofPairs (G.crossOracle \ F) ∈ 𝒢 := by
      intro F
      induction F, F.toFinite using Set.Finite.induction_on with
      | empty => rwa [Set.sdiff_empty, BipartiteGraph.ofPairs_crossOracle]
      | @insert x F _ _ ih =>
        have e : G.crossOracle \ insert x F = (G.crossOracle \ F) \ {x} := by
          rw [Set.sdiff_sdiff, Set.union_singleton]
        rw [e]
        by_cases hx : x ∈ G.crossOracle \ F
        · exact h _ ih x hx
        · rwa [Set.sdiff_singleton_eq_self hx]
    have := key (G.crossOracle \ H.crossOracle)
    rwa [Set.sdiff_sdiff_cancel_left (BipartiteGraph.le_iff.1 hHG),
      BipartiteGraph.ofPairs_crossOracle] at this

/-- **Section 2, the theorem of Yao** (p. 1823; A. C.-C. Yao, 1988): every monotone property of
bipartite graphs with given finite classes that is not trivial is evasive. -/
theorem section_2_yao [Finite A] [Finite B] (h𝒢 : IsBipartiteGraphProperty 𝒢) (h : IsLowerSet 𝒢)
    (hne : 𝒢 ≠ ∅) (huniv : 𝒢 ≠ Set.univ) : IsEvasiveBipartiteGraphProperty 𝒢 :=
  isEvasiveBipartiteGraphProperty h𝒢 h (Set.nonempty_iff_ne_empty.2 hne) huniv

end Bipartite

end TopologicalMethods
