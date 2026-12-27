module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Chapter 12: Clique number, independence number and chromatic number

J. Matoušek, *Lectures on Discrete Geometry*, Section 12.1, p. 290.
-/

public section

open Finset

namespace LecturesOnDiscreteGeometry

/-- **Graph parameters** (p. 290) of a finite graph `G`. The clique number `ω(G)` is the largest
size of a complete subgraph, the independence number `α(G)` is the largest size of an independent
set, and `α(G) = ω(Gᶜ)` for the complement `Gᶜ`, which has the edges `uv` with `u ≠ v` that are not
edges of `G`. The chromatic number `χ(G)` is the smallest number of colors for which there is a
coloring of the vertices with different colors at the ends of every edge. An induced subgraph on a
set `W` has all edges of `G` with both ends in `W`. For every graph `χ(G) ≥ ω(G)`. -/
theorem page_290_graph_parameters {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ((∃ K : Finset V, G.IsClique K ∧ #K = G.cliqueNum) ∧
      ∀ K : Finset V, G.IsClique K → #K ≤ G.cliqueNum) ∧
    ((∃ I : Finset V, G.IsIndepSet I ∧ #I = G.indepNum) ∧
      ∀ I : Finset V, G.IsIndepSet I → #I ≤ G.indepNum) ∧
    (∀ u v, Gᶜ.Adj u v ↔ u ≠ v ∧ ¬ G.Adj u v) ∧ G.indepNum = Gᶜ.cliqueNum ∧
    (∀ (W : Set V) (u v : W), (G.induce W).Adj u v ↔ G.Adj u v) ∧
    (∀ k : ℕ, G.chromaticNumber ≤ k ↔
      ∃ c : V → Fin k, ∀ u v, G.Adj u v → c u ≠ c v) ∧
    G.cliqueNum ≤ G.chromaticNumber := by
  refine ⟨⟨?_, fun K hK => hK.card_le_cliqueNum⟩, ⟨?_, fun I hI => hI.card_le_indepNum⟩,
    fun u v => G.compl_adj u v, G.cliqueNum_compl.symm, fun W u v => Iff.rfl, fun k => ?_,
    G.cliqueNum_le_chromaticNumber⟩
  · obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
    exact ⟨K, hK.1, hK.2⟩
  · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    exact ⟨I, hI.1, hI.2⟩
  · rw [SimpleGraph.chromaticNumber_le_iff_colorable]
    exact ⟨fun ⟨c⟩ => ⟨c, fun u v h => c.valid h⟩, fun ⟨c, hc⟩ => ⟨.mk c fun {u v} h => hc u v h⟩⟩

end LecturesOnDiscreteGeometry
