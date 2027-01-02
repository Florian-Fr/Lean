module

public import RipsApproximation.Factorization
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

/-!
# Graphs with the shortest path metric

* `RipsApproximation.graphSpace`: the vertex set of a connected graph with the shortest path metric.
* `RipsApproximation.graphPower`, `RipsApproximation.cliqueComplex`: graph powers and clique
  complexes.
* `RipsApproximation.graphComplex`: a graph as a simplicial complex of dimension at most one.
* `RipsApproximation.lemma_2_1`: Lemma 2.1 of arXiv:2607.06524, `VR(V(G))_s = Cl(G^⌊s⌋)`.
* `RipsApproximation.multipartiteSpace`: the metric space `Z_{p,m}` of the complete `p`-partite
  graph with `m` vertices in each part, for `p ≥ 2` and `m ≥ 1`, and its Vietoris–Rips and Čech
  complexes at the scales `1 ≤ s < 2`.
-/

open scoped NNReal

namespace RipsApproximation

/-- The `j`-th power of a graph: distinct vertices are adjacent if their distance is at most `j`. -/
def graphPower {V : Type*} (G : SimpleGraph V) (j : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ j
  symm.symm _ _ h := ⟨h.1.symm, G.edist_comm ▸ h.2⟩

/-- The clique complex of a graph: the simplices are the nonempty finite cliques. -/
def cliqueComplex {V : Type*} (G : SimpleGraph V) : AbstractSimplicialComplex V where
  faces := {σ | σ.Nonempty ∧ G.IsClique (σ : Set V)}
  isRelLowerSet_faces _ h := ⟨h.1, fun _ hs hne => ⟨hne, h.2.subset (Finset.coe_subset.2 hs)⟩⟩
  singleton_mem v := by simp

/-- A graph as a simplicial complex of dimension at most one: the simplices are the vertices and the
edges. -/
def graphComplex {V : Type*} (G : SimpleGraph V) : AbstractSimplicialComplex V where
  faces := {σ | σ.Nonempty ∧ σ.card ≤ 2 ∧ G.IsClique (σ : Set V)}
  isRelLowerSet_faces _ h := ⟨h.1, fun _ hs hne =>
    ⟨hne, (Finset.card_le_card hs).trans h.2.1, h.2.2.subset (Finset.coe_subset.2 hs)⟩⟩
  singleton_mem v := by simp

/-- The vertex set of a connected finite graph with the shortest path metric. -/
noncomputable def graphSpace {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) : FiniteMetricSpace where
  carrier := V
  metricSpace :=
    { dist := fun u v => G.dist u v
      dist_self := fun u => by simp
      dist_comm := fun u v => by rw [G.dist_comm]
      dist_triangle := fun u v w => by exact_mod_cast hG.dist_triangle
      eq_of_dist_eq_zero := fun h => hG.dist_eq_zero_iff.1 (by exact_mod_cast h) }

section

variable {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)

theorem dist_graphSpace (u v : V) :
    dist (α := graphSpace G hG) u v = G.dist u v := rfl

theorem card_graphSpace : (graphSpace G hG).card = Fintype.card V := rfl

/-- **Lemma 2.1 of arXiv:2607.06524**. Let `G` be a connected graph and `X` its vertex set with the
shortest path metric. Then `VR(X)_s = Cl(G^⌊s⌋)` for every `s ≥ 0`. In particular
`VR(X)_s = VR(X)_⌊s⌋` for every `s ≥ 0`, and `VR(X)_1 = Cl(G)`. -/
theorem lemma_2_1 :
    (∀ s : ℝ≥0, ripsComplexAt (graphSpace G hG) s = cliqueComplex (graphPower G ⌊s⌋₊)) ∧
      (∀ s : ℝ≥0, ripsComplexAt (graphSpace G hG) s = ripsComplexAt (graphSpace G hG) ⌊s⌋₊) ∧
      ripsComplexAt (graphSpace G hG) 1 = cliqueComplex G := by
  have h₁ (s : ℝ≥0) : ripsComplexAt (graphSpace G hG) s = cliqueComplex (graphPower G ⌊s⌋₊) := by
    refine SetLike.ext fun σ => and_congr_right fun _ => ?_
    have h (u v : V) : (dist (α := graphSpace G hG) u v ≤ s) ↔ G.edist u v ≤ (⌊s⌋₊ : ℕ) := by
      rw [dist_graphSpace, ← (hG u v).coe_dist_eq_edist, Nat.cast_le, Nat.le_floor_iff zero_le,
        ← NNReal.coe_le_coe, NNReal.coe_natCast]
    refine ⟨fun hσ u hu v hv huv => ⟨huv, (h u v).1 (hσ u hu v hv)⟩, fun hσ u hu v hv => ?_⟩
    rcases eq_or_ne u v with rfl | huv
    · simp
    · exact (h u v).2 (hσ hu hv huv).2
  refine ⟨h₁, fun s => by rw [h₁, h₁, Nat.floor_natCast], (h₁ 1).trans ?_⟩
  congr 1
  ext u v
  rw [Nat.floor_one]
  refine ⟨fun h => ?_, fun h => ⟨h.ne, ?_⟩⟩
  · exact (SimpleGraph.edist_le_one_iff_adj_or_eq.1 h.2).resolve_right h.1
  · exact SimpleGraph.edist_le_one_iff_adj_or_eq.2 (Or.inl h)

/-- For `1 ≤ s < 2` two points have distance at most `s` if they are equal or adjacent. -/
theorem dist_graphSpace_le_iff {s : ℝ≥0} (h₁ : 1 ≤ s) (h₂ : s < 2) (u v : V) :
    dist (α := graphSpace G hG) u v ≤ s ↔ G.Adj u v ∨ u = v := by
  have h₃ : ⌊s⌋₊ = 1 := (Nat.floor_eq_iff zero_le).2 ⟨by simpa using h₁, by
    norm_num; exact h₂⟩
  rw [dist_graphSpace, ← SimpleGraph.edist_le_one_iff_adj_or_eq, ← (hG u v).coe_dist_eq_edist,
    ← NNReal.coe_natCast, NNReal.coe_le_coe, ← Nat.le_floor_iff zero_le, h₃, Nat.cast_le_one]

end

/-! ### Complete multipartite graphs -/

theorem connected_completeEquipartiteGraph (n m : ℕ) :
    (SimpleGraph.completeEquipartiteGraph (n + 2) (m + 1)).Connected := by
  have h (u v : Fin (n + 2) × Fin (m + 1)) (h : u.1 ≠ v.1) :
      (SimpleGraph.completeEquipartiteGraph (n + 2) (m + 1)).Reachable u v :=
    SimpleGraph.Adj.reachable (SimpleGraph.completeEquipartiteGraph_adj.2 h)
  have : Nonempty (Fin (n + 2) × Fin (m + 1)) := ⟨(0, 0)⟩
  refine ⟨fun u v => ?_⟩
  by_cases huv : u.1 = v.1
  · obtain ⟨i, hi⟩ := exists_ne u.1
    exact (h u (i, 0) hi.symm).trans (h (i, 0) v fun h' => hi (h'.trans huv.symm))
  · exact h u v huv

/-- The metric space `Z_{p,m}` with `p = n + 2` and `m + 1` in place of `m`: the vertex set of the
complete `p`-partite graph with `m + 1` vertices in each part, with the shortest path metric. -/
noncomputable def multipartiteSpace (n m : ℕ) : FiniteMetricSpace :=
  graphSpace (SimpleGraph.completeEquipartiteGraph (n + 2) (m + 1))
    (connected_completeEquipartiteGraph n m)

theorem card_multipartiteSpace (n m : ℕ) : (multipartiteSpace n m).card = (n + 2) * (m + 1) := by
  refine (card_graphSpace _).trans ?_
  simp

variable {n m : ℕ} {s : ℝ≥0}

/-- The part of a vertex. -/
def part (u : multipartiteSpace n m) : Fin (n + 2) := Prod.fst (α := Fin (n + 2)) u

theorem dist_multipartiteSpace_le_iff (h₁ : 1 ≤ s) (h₂ : s < 2) (u v : multipartiteSpace n m) :
    dist u v ≤ s ↔ (part u = part v → u = v) := by
  refine (dist_graphSpace_le_iff _ h₁ h₂ u v).trans ?_
  exact (or_congr SimpleGraph.completeEquipartiteGraph_adj Iff.rfl).trans imp_iff_not_or.symm

/-- The simplices of `VR(Z_{p,m})_s` for `1 ≤ s < 2` are the nonempty sets with at most one vertex
in each part. -/
theorem mem_ripsComplexAt_multipartiteSpace (h₁ : 1 ≤ s) (h₂ : s < 2)
    {σ : Finset (multipartiteSpace n m)} :
    σ ∈ ripsComplexAt (multipartiteSpace n m) s ↔
      σ.Nonempty ∧ Set.InjOn part (σ : Set (multipartiteSpace n m)) := by
  refine and_congr_right fun _ => ?_
  simp only [dist_multipartiteSpace_le_iff h₁ h₂]
  exact ⟨fun h a ha b hb => h a ha b hb, fun h a ha b hb => h ha hb⟩

/-- The simplices of the intrinsic Čech complex of `Z_{p,m}` at a scale `1 ≤ s < 2` are the nonempty
sets with at most one vertex in one of the parts. -/
theorem mem_cechComplexAt_multipartiteSpace (h₁ : 1 ≤ s) (h₂ : s < 2)
    {σ : Finset (multipartiteSpace n m)} :
    σ ∈ cechComplexAt (multipartiteSpace n m) s ↔
      σ.Nonempty ∧ ∃ l, ∀ a ∈ σ, ∀ b ∈ σ, part a = l → part b = l → a = b := by
  refine and_congr_right fun _ => ?_
  simp only [Metric.mem_closedBall, dist_multipartiteSpace_le_iff h₁ h₂]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨part y, fun a ha b hb hal hbl => (hy a ha hal.symm).symm.trans (hy b hb hbl.symm)⟩
  · rintro ⟨l, hl⟩
    by_cases h : ∃ a ∈ σ, part a = l
    · obtain ⟨a, ha, rfl⟩ := h
      exact ⟨a, fun b hb hab => hl a ha b hb rfl hab.symm⟩
    · exact ⟨((l, 0) : Fin (n + 2) × Fin (m + 1)), fun b hb hbl => absurd ⟨b, hb, hbl.symm⟩ h⟩

end RipsApproximation
