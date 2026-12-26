module

public import TopComb.EvasiveProperties.BipartiteGraphs
public import TopComb.EvasiveProperties.EdgeColorings
public import TopComb.EvasiveProperties.OrbitSums
public import TopComb.EvasiveProperties.SixVertices

/-!
# Evasive monotone properties by Euler characteristics of fixed point sets

A family of subsets of a finite set is evasive if every strategy that decides by questions "is `v`
in the set?" whether a set belongs to the family has to ask about all elements in the worst case. If
a family that contains with a set all its subsets is not evasive, then its complex is collapsible,
and by the theorem of Oliver the fixed point set of a finite group that has a normal `p`-subgroup
with cyclic quotient has the Euler characteristic `1`. The simplices of the fixed point set are the
members of the family that are unions of orbits, so that these can be counted with signs.

* `OrbitSums`: the sum of `(-1) ^ |T|` over the sets `T` of orbits whose union belongs to the family
  is `0` (`sum_orbitUnion_eq_zero`); the same for the sets of orbits that contain a fixed point, if
  the symmetries of the family are transitive (`sum_orbitUnion_link_eq_zero`); negations
  (`isEvasiveProblem_compl_iff`).
* `BipartiteGraphs`: monotone properties of bipartite graphs with given classes are evasive if some
  but not every graph has the property (`isEvasiveBipartiteGraphProperty`; A. C.-C. Yao, 1988).
* `EdgeColorings`: the sums for graph properties (`sum_colorGraph_eq_zero`,
  `sum_colorGraph_link_eq_zero`); the orbits on the pairs of vertices are given by a coloring.
* `SixVertices`: the evasiveness conjecture for six vertices
  (`isEvasiveGraphProperty_of_card_eq_six`; J. Kahn, M. Saks, D. Sturtevant, 1984), and for at most
  nine vertices (`isEvasiveGraphProperty_of_card_le_nine`).

The definitions of evasive problems, graph properties and their complexes, and the case of a prime
power number of vertices are in `TopComb.Evasive`.

As an example, the property of having no triangle is evasive for graphs on six vertices, and the
property of having at most one edge is evasive for bipartite graphs with nonempty finite classes and
at least two pairs.
-/

public section

namespace TopComb.EvasiveProperties

/-- **Example**: on six vertices, the property that a graph contains no triangle is evasive. -/
theorem isEvasiveGraphProperty_cliqueFree_three {V : Type*} (hV : Nat.card V = 6) :
    IsEvasiveGraphProperty {G : SimpleGraph V | G.CliqueFree 3} := by
  have : Finite V := Nat.finite_of_card_ne_zero (hV ▸ by decide)
  refine isEvasiveGraphProperty_of_card_eq_six hV (fun G H ⟨f⟩ hG => ?_)
    (fun G H hHG hG => hG.anti hHG) ⟨⊥, SimpleGraph.cliqueFree_bot (by decide)⟩ fun h => ?_
  · exact SimpleGraph.CliqueFree.comap f.symm.toEmbedding.isContained hG
  · have := Fintype.ofFinite V
    have h1 : (⊤ : SimpleGraph V) ∈ {G : SimpleGraph V | G.CliqueFree 3} := h ▸ Set.mem_univ _
    obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := 3)
      (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hV]; decide)
    exact h1 t ⟨fun _ _ _ _ hxy => hxy, ht⟩

/-- **Example**: the property that a bipartite graph has at most one edge is evasive if both classes
are finite and there are at least two pairs. -/
theorem isEvasiveBipartiteGraphProperty_subsingleton {A B : Type*} [Finite A] [Finite B]
    [Nontrivial (A × B)] :
    IsEvasiveBipartiteGraphProperty {G : BipartiteGraph A B | G.crossOracle.Subsingleton} := by
  refine isEvasiveBipartiteGraphProperty (isBipartiteGraphProperty_iff_perm.2 fun σ τ S hS => ?_)
    (fun G H hHG hG => hG.anti (BipartiteGraph.le_iff.1 hHG))
    ⟨BipartiteGraph.ofPairs ∅, Set.subsingleton_empty⟩ fun h => ?_
  · exact Set.Subsingleton.image hS _
  · have h1 : BipartiteGraph.ofPairs Set.univ ∈
        {G : BipartiteGraph A B | G.crossOracle.Subsingleton} := h ▸ Set.mem_univ _
    exact Set.nontrivial_univ.not_subsingleton h1

end TopComb.EvasiveProperties
