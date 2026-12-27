module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TopComb.Combinatorics.TriangleFreeIndependence

/-!
# Perfect graphs

A graph `G` is perfect if for every induced subgraph the chromatic number is equal to the clique
number. Perfect graphs form a class that is closed under isomorphisms and induced subgraphs. An odd
cycle with at least five vertices is not perfect: its clique number is `2`, and its chromatic number
is `3`. More generally there are graphs with clique number `2` and arbitrarily large chromatic
number.

## Main results

* `IsPerfectGraph G`: every induced subgraph `H` of `G` satisfies `χ(H) = ω(H)`.
* `IsPerfectGraph.of_isIndContained`: induced subgraphs of perfect graphs are perfect.
* `cliqueNum_cycleGraph`, `not_isPerfectGraph_cycleGraph`: odd cycles.
* `exists_cliqueNum_eq_two_lt_chromaticNumber`: the chromatic number is not bounded by a function
  of the clique number.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 12.1.
-/

@[expose] public section

open Finset

namespace TopComb

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- **Perfect graphs.** A finite graph `G` is perfect if for each set `s` of vertices the subgraph
induced on `s` has the same chromatic number and clique number. -/
def IsPerfectGraph (G : SimpleGraph V) : Prop :=
  ∀ s : Set V, (G.induce s).chromaticNumber = (G.induce s).cliqueNum

/-- The clique number of an induced subgraph is at most the clique number of the graph. -/
theorem cliqueNum_le_of_embedding [Finite W] (f : G ↪g H) : G.cliqueNum ≤ H.cliqueNum := by
  classical
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  rw [← hK.2, ← card_map f.toEmbedding]
  refine SimpleGraph.IsClique.card_le_cliqueNum ?_
  rw [coe_map]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  exact f.map_adj_iff.2 (hK.1 ha hb fun h => hab (congrArg f h))

/-- Isomorphic finite graphs have the same clique number. -/
theorem cliqueNum_congr [Finite V] (e : G ≃g H) : G.cliqueNum = H.cliqueNum :=
  have : Finite W := Finite.of_equiv V e.toEquiv
  le_antisymm (cliqueNum_le_of_embedding e.toEmbedding)
    (cliqueNum_le_of_embedding e.symm.toEmbedding)

/-- A graph is perfect iff every induced subgraph `H` has a coloring with `ω(H)` colors. -/
theorem isPerfectGraph_iff_colorable :
    IsPerfectGraph G ↔ ∀ s : Set V, (G.induce s).Colorable (G.induce s).cliqueNum :=
  forall_congr' fun s => ⟨fun h => SimpleGraph.chromaticNumber_le_iff_colorable.1 h.le,
    fun h => le_antisymm (SimpleGraph.chromaticNumber_le_iff_colorable.2 h)
      (G.induce s).cliqueNum_le_chromaticNumber⟩

namespace IsPerfectGraph

/-- A perfect graph has equal chromatic number and clique number. -/
theorem chromaticNumber_eq [Finite V] (hG : IsPerfectGraph G) :
    G.chromaticNumber = G.cliqueNum := by
  rw [← SimpleGraph.chromaticNumber_congr G.induceUnivIso, hG Set.univ,
    cliqueNum_congr G.induceUnivIso]

/-- **Induced subgraphs of perfect graphs are perfect.** -/
theorem of_isIndContained [Finite W] (hG : IsPerfectGraph G)
    (h : H.IsIndContained G) : IsPerfectGraph H := by
  obtain ⟨f⟩ := h
  intro t
  let e := SimpleGraph.Embedding.isoInduceRange (f.comp (SimpleGraph.Embedding.induce t))
  rw [SimpleGraph.chromaticNumber_congr e, hG, cliqueNum_congr e]

/-- The subgraphs `G.induce s` of a perfect graph `G` are perfect. -/
theorem induce [Finite V] (hG : IsPerfectGraph G) (s : Set V) : IsPerfectGraph (G.induce s) :=
  hG.of_isIndContained ⟨SimpleGraph.Embedding.induce s⟩

end IsPerfectGraph

/-- Perfectness is invariant under isomorphisms. -/
theorem isPerfectGraph_congr [Finite V] (e : G ≃g H) : IsPerfectGraph G ↔ IsPerfectGraph H :=
  have : Finite W := Finite.of_equiv V e.toEquiv
  ⟨fun h => h.of_isIndContained ⟨e.symm.toEmbedding⟩,
    fun h => h.of_isIndContained ⟨e.toEmbedding⟩⟩

/-- A graph without triangles that has an edge has the clique number `2`. -/
theorem cliqueNum_eq_two_of_cliqueFree_three [Finite V] (h₃ : G.CliqueFree 3) {u v : V}
    (huv : G.Adj u v) : G.cliqueNum = 2 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
    by_contra! h
    exact h₃.mono h K hK
  · have hK : G.IsClique ({u, v} : Finset V) := by
      simpa using SimpleGraph.isClique_pair.2 fun _ => huv
    simpa [card_pair huv.ne] using hK.card_le_cliqueNum

private theorem eq_of_val_sub_eq_one {n : ℕ} {u v : Fin n} (h : (u - v).val = 1) :
    u.val = v.val + 1 ∨ u.val = 0 ∧ v.val + 1 = n := by
  have hu := u.2
  have hv := v.2
  replace h : (n - v.val + u.val) % n = 1 := h
  rcases lt_or_ge (n - v.val + u.val) n with h' | h'
  · rw [Nat.mod_eq_of_lt h'] at h
    lia
  · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by lia)] at h
    lia

/-- A cycle with at least four vertices has no triangles. -/
theorem cliqueFree_three_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    (SimpleGraph.cycleGraph n).CliqueFree 3 := by
  intro K hK
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hK
  rw [SimpleGraph.cycleGraph_adj'] at hab hac hbc
  have hab := hab.imp eq_of_val_sub_eq_one eq_of_val_sub_eq_one
  have hac := hac.imp eq_of_val_sub_eq_one eq_of_val_sub_eq_one
  have hbc := hbc.imp eq_of_val_sub_eq_one eq_of_val_sub_eq_one
  lia

/-- The clique number of a cycle with at least four vertices is `2`. -/
theorem cliqueNum_cycleGraph {n : ℕ} (hn : 4 ≤ n) : (SimpleGraph.cycleGraph n).cliqueNum = 2 := by
  refine cliqueNum_eq_two_of_cliqueFree_three (cliqueFree_three_cycleGraph hn)
    (u := ⟨0, by lia⟩) (v := ⟨1, by lia⟩) ?_
  simp [SimpleGraph.cycleGraph_adj', Fin.sub_val_of_le]

/-- **Odd cycles** with at least five vertices are not perfect. -/
theorem not_isPerfectGraph_cycleGraph {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsPerfectGraph (SimpleGraph.cycleGraph (2 * k + 1)) := by
  intro h
  have h' := h.chromaticNumber_eq
  rw [SimpleGraph.chromaticNumber_cycleGraph_of_odd _ (by lia) ⟨k, rfl⟩,
    cliqueNum_cycleGraph (by lia)] at h'
  exact absurd h' (by decide)

/-- **Clique number `2` and large chromatic number.** For each `n` there is a finite
graph with clique number `2` and chromatic number larger than `n`. -/
theorem exists_cliqueNum_eq_two_lt_chromaticNumber (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.cliqueNum = 2 ∧ n < G.chromaticNumber := by
  classical
  obtain ⟨V, hV, G, hpos, h₃, hα⟩ :=
    exists_cliqueFree_three_indepNum_lt (ε := 1 / (n + 2 : ℕ)) (by positivity)
  have hn : ¬ G.Colorable (n + 1) := by
    rintro ⟨c⟩
    have hsum : Fintype.card V = ∑ i, #{v | c v = i} := by
      rw [← card_univ, card_eq_sum_card_fiberwise (f := c) (t := univ) (by simp)]
    have hle (i : Fin (n + 1)) : #{v | c v = i} ≤ G.indepNum := by
      refine SimpleGraph.IsIndepSet.card_le_indepNum fun u hu v hv _ huv => c.valid huv ?_
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      rw [hu, hv]
    have h1 : Fintype.card V ≤ (n + 1) * G.indepNum := by
      rw [hsum]
      exact (sum_le_sum fun i _ => hle i).trans (by simp)
    have h2 : ((n + 2 : ℕ) : ℝ) * G.indepNum < Fintype.card V := by
      rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity)] at hα
      linarith
    have h3 : (n + 2) * G.indepNum < Fintype.card V := by exact_mod_cast h2
    lia
  have hlt : (n : ℕ∞) + 1 < G.chromaticNumber := by
    by_contra! h
    exact hn (SimpleGraph.chromaticNumber_le_iff_colorable.1 (by exact_mod_cast h))
  refine ⟨V, hV, G, ?_, lt_of_le_of_lt (by simp) hlt⟩
  obtain ⟨u, v, huv⟩ : ∃ u v, G.Adj u v := by
    by_contra! h
    refine hn (SimpleGraph.Colorable.mono (n := 1) (by lia) ?_)
    exact ⟨.mk (fun _ => 0) fun {u v} huv => (h u v huv).elim⟩
  exact cliqueNum_eq_two_of_cliqueFree_three h₃ huv

end TopComb
