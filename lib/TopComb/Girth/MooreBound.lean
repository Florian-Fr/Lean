module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Ring

/-!
# Graphs without short cycles: paths and the Moore bounds

In a graph without cycles of length at most `ℓ` two different paths with the same ends have together
more than `ℓ` edges. So the vertices at a distance of at most `k` from a given vertex form a tree if
`2 k ≤ ℓ`, and the number of the vertices grows at least like a power of the minimum degree minus
`1`. This gives the Moore bounds.

## Main results

* `eq_of_isPath_of_add_lt_egirth`: two paths with the same ends and together fewer edges than the
  shortest cycle are equal.
* `mem_edges_of_isPath_of_lt_egirth`: a path between adjacent vertices with fewer edges than the
  shortest cycle minus `1` is this edge.
* `one_add_mul_sum_le_card_of_lt_egirth`: a graph with the minimum degree `δ` and girth greater than
  `2 k` has at least `1 + δ ∑_{i<k} (δ - 1)^i` vertices.
* `two_mul_sum_le_card_of_le_egirth`: a graph with the minimum degree `δ ≥ 1` and girth at least
  `2 k` has at least `2 ∑_{i<k} (δ - 1)^i` vertices.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.3.
* N. Biggs, *Algebraic Graph Theory*, 2nd edition (1993), Chapter 23.
-/

public section

open Finset SimpleGraph

namespace TopComb.Girth

variable {V : Type*} {G : SimpleGraph V} {u v w : V}

/-! ### Short paths are unique -/

/-- **Short paths are unique.** Two paths with the same ends and together fewer edges than the
shortest cycle are equal. -/
theorem eq_of_isPath_of_add_lt_egirth {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (h : ((p.length + q.length : ℕ) : ℕ∞) < G.egirth) : p = q := by
  classical
  let H : SimpleGraph V := fromEdgeSet {e | e ∈ p.edges ++ q.edges}
  have hle : H ≤ G := by
    intro a b hab
    rw [fromEdgeSet_adj, Set.mem_ofPred_eq, List.mem_append] at hab
    exact hab.1.elim (fun h => p.edges_subset_edgeSet h) fun h => q.edges_subset_edgeSet h
  have hH : ∀ e ∈ p.edges ++ q.edges, e ∈ H.edgeSet := by
    intro e he
    have h1 : e ∈ G.edgeSet := (List.mem_append.1 he).elim (fun h => p.edges_subset_edgeSet h)
      fun h => q.edges_subset_edgeSet h
    rw [edgeSet_fromEdgeSet]
    exact ⟨he, G.not_isDiag_of_mem_edgeSet h1⟩
  have hacyc : H.IsAcyclic := by
    intro a c hc
    have h1 : c.length ≤ p.length + q.length := by
      rw [← c.length_edges, ← p.length_edges, ← q.length_edges, ← List.length_append]
      refine (hc.isTrail.edges_nodup.subperm fun e he => ?_).length_le
      have h2 := c.edges_subset_edgeSet he
      rw [edgeSet_fromEdgeSet] at h2
      exact h2.1
    have h2 := (hc.mapLe hle).egirth_le_length
    rw [Walk.length_map] at h2
    exact absurd (h2.trans (by exact_mod_cast h1)) (not_le.2 h)
  have hp' : ∀ e ∈ p.edges, e ∈ H.edgeSet := fun e he => hH e (List.mem_append_left _ he)
  have hq' : ∀ e ∈ q.edges, e ∈ H.edgeSet := fun e he => hH e (List.mem_append_right _ he)
  have h1 := (hacyc.subsingleton_path u v).elim ⟨_, hp.transfer hp'⟩ ⟨_, hq.transfer hq'⟩
  have h2 := congrArg (fun r : H.Path u v => r.1.support) h1
  simp only [Walk.support_transfer] at h2
  exact Walk.ext_support h2

/-- A path between adjacent vertices, whose number of edges plus `1` is smaller than the length of
the shortest cycle, contains the edge between them. -/
theorem mem_edges_of_isPath_of_lt_egirth (huv : G.Adj u v) {p : G.Walk u v} (hp : p.IsPath)
    (h : ((p.length + 1 : ℕ) : ℕ∞) < G.egirth) : s(u, v) ∈ p.edges := by
  have h1 : huv.toWalk.IsPath := by simp [huv.ne]
  rw [eq_of_isPath_of_add_lt_egirth hp h1 (by simpa using h)]
  simp

/-- After the deletion of the edge `{u, v}` the distance of `u` and `v` is at least the length of
the shortest cycle minus `1`. -/
theorem not_edist_le_of_deleteEdges (huv : G.Adj u v) {k : ℕ} (h : ((k + 1 : ℕ) : ℕ∞) < G.egirth) :
    ¬(G.deleteEdges {s(u, v)}).edist u v ≤ k := by
  classical
  intro hk
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hk)
  have hpk : p.length ≤ k := by exact_mod_cast hp.le.trans hk
  have hle : G.deleteEdges {s(u, v)} ≤ G := deleteEdges_le _
  have h1 := mem_edges_of_isPath_of_lt_egirth huv (p.bypass_isPath.mapLe hle) (by
    refine lt_of_le_of_lt ?_ h
    rw [Walk.length_map]
    exact_mod_cast Nat.succ_le_succ (p.length_bypass_le_length.trans hpk))
  rw [Walk.edges_mapLe_eq_edges] at h1
  have h2 := p.bypass.edges_subset_edgeSet h1
  simp at h2

/-! ### The growth of the balls -/

/-- The vertex before `w` on the way from `u`: if `2 (j + 1)` is smaller than the length of the
shortest cycle, then a vertex `w` with a distance at least `j` from `u` has at most one neighbour
with a distance at most `j` from `u`. -/
private theorem unique_neighbor {j : ℕ} (hj : ((2 * (j + 1) : ℕ) : ℕ∞) < G.egirth)
    (hw : (j : ℕ∞) ≤ G.edist u w) {x y : V} (hx : G.Adj x w) (hy : G.Adj y w)
    (hxj : G.edist u x ≤ j) (hyj : G.edist u y ≤ j) : x = y := by
  classical
  have key : ∀ z, G.Adj z w → G.edist u z ≤ j →
      ∃ p : G.Walk u w, p.IsPath ∧ p.length ≤ j + 1 ∧ p.penultimate = z := by
    intro z hz hzj
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top j) hzj)
    have hpj : p.length ≤ j := by exact_mod_cast hp.le.trans hzj
    have hpath : p.IsPath := p.isPath_of_length_eq_dist (by
      rw [dist, ← hp]
      rfl)
    have hws : w ∉ p.support := fun hws => by
      have h1 := p.length_takeUntil_lt_length hws hz.ne'
      have h2 : (j : ℕ∞) ≤ (p.takeUntil w hws).length := hw.trans (edist_le _)
      have h3 : j ≤ (p.takeUntil w hws).length := by exact_mod_cast h2
      omega
    exact ⟨p.concat hz, hpath.concat hws hz, by simpa using hpj, Walk.penultimate_concat _ _⟩
  obtain ⟨p, hp, hpl, rfl⟩ := key x hx hxj
  obtain ⟨q, hq, hql, rfl⟩ := key y hy hyj
  rw [eq_of_isPath_of_add_lt_egirth hp hq (lt_of_le_of_lt (by exact_mod_cast (by omega)) hj)]

variable [Fintype V] [DecidableRel G.Adj]

open scoped Classical in
/-- **The growth of the balls.** Let `2 K` be smaller than the length of the shortest cycle. If `u`
has a degree at least `d`, and all other vertices at a distance smaller than `K` from `u` have a
degree at least `e + 1`, then at least `1 + d ∑_{i<K} e^i` vertices have a distance at most `K` from
`u`. -/
theorem one_add_mul_sum_le_card_ball (u : V) {K d e : ℕ} (hK : ((2 * K : ℕ) : ℕ∞) < G.egirth)
    (hu : d ≤ G.degree u) (he : ∀ w, w ≠ u → G.edist u w < K → e + 1 ≤ G.degree w) :
    1 + d * ∑ i ∈ range K, e ^ i ≤ #{w | G.edist u w ≤ K} := by
  let S : ℕ → Finset V := fun i => {w | G.edist u w = i}
  have hS : ∀ {i w}, w ∈ S i ↔ G.edist u w = i := fun {i w} => mem_filter_univ w
  have h0 : #(S 0) = 1 := card_eq_one.2 ⟨u, by
    ext w
    rw [hS, Nat.cast_zero, edist_eq_zero_iff, mem_singleton, eq_comm]⟩
  have h1 : d ≤ #(S 1) := hu.trans (by
    rw [← card_neighborFinset_eq_degree]
    exact card_le_card fun w hw => hS.2 (by
      rw [Nat.cast_one, edist_eq_one_iff_adj]
      exact (mem_neighborFinset _ _ _).1 hw))
  have hstep : ∀ i, 1 ≤ i → i < K → #(S i) * e ≤ #(S (i + 1)) := by
    intro i hi hiK
    have hj : ((2 * (i + 1) : ℕ) : ℕ∞) < G.egirth :=
      lt_of_le_of_lt (by exact_mod_cast (by omega)) hK
    rw [← mul_one #(S (i + 1))]
    refine card_mul_le_card_mul G.Adj (fun w hw => ?_) fun x hx => ?_
    · rw [hS] at hw
      have hwu : w ≠ u := by
        rintro rfl
        rw [edist_self] at hw
        exact absurd (show 0 = i by exact_mod_cast hw) (by omega)
      have hdeg := he w hwu (by rw [hw]; exact_mod_cast hiK)
      have hcover : G.neighborFinset w ⊆
          (S (i + 1)).bipartiteAbove G.Adj w ∪ ({x | G.Adj x w ∧ G.edist u x ≤ i} : Finset V) := by
        intro x hx
        rw [mem_neighborFinset] at hx
        rw [mem_union, mem_bipartiteAbove, hS, mem_filter_univ]
        by_cases hxi : G.edist u x ≤ i
        · exact .inr ⟨hx.symm, hxi⟩
        · refine .inl ⟨le_antisymm ?_ ?_, hx⟩
          · refine (G.edist_triangle (v := w)).trans ?_
            rw [hw, edist_eq_one_iff_adj.2 hx]
            exact le_rfl
          · exact Order.add_one_le_of_lt (not_le.1 hxi)
      have hone : #({x | G.Adj x w ∧ G.edist u x ≤ i} : Finset V) ≤ 1 := by
        refine card_le_one.2 fun x hx y hy => ?_
        rw [mem_filter_univ] at hx hy
        exact unique_neighbor hj hw.ge hx.1 hy.1 hx.2 hy.2
      have h2 := (card_le_card hcover).trans (card_union_le _ _)
      rw [card_neighborFinset_eq_degree] at h2
      omega
    · rw [hS] at hx
      refine card_le_one.2 fun w hw y hy => ?_
      rw [mem_bipartiteBelow, hS] at hw hy
      exact unique_neighbor hj (hx.ge.trans' (by exact_mod_cast i.le_succ)) hw.2 hy.2 hw.1.le
        hy.1.le
  have hpow : ∀ i, i < K → d * e ^ i ≤ #(S (i + 1)) := by
    intro i
    induction i with
    | zero => exact fun _ => by simpa using h1
    | succ i ih =>
      intro hi
      calc d * e ^ (i + 1) = d * e ^ i * e := by ring
        _ ≤ #(S (i + 1)) * e := Nat.mul_le_mul_right _ (ih (by omega))
        _ ≤ _ := hstep (i + 1) (by omega) hi
  have hdisj : ((range (K + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ hij
    refine disjoint_left.2 fun w hi hj => hij ?_
    rw [hS] at hi hj
    exact_mod_cast hi.symm.trans hj
  calc 1 + d * ∑ i ∈ range K, e ^ i = #(S 0) + ∑ i ∈ range K, d * e ^ i := by rw [h0, mul_sum]
    _ ≤ #(S 0) + ∑ i ∈ range K, #(S (i + 1)) := by
      gcongr with i hi
      exact hpow i (mem_range.1 hi)
    _ = ∑ i ∈ range (K + 1), #(S i) := by rw [sum_range_succ', add_comm]
    _ = #((range (K + 1)).biUnion S) := (card_biUnion hdisj).symm
    _ ≤ _ := card_le_card fun w hw => by
      obtain ⟨i, hi, hiw⟩ := mem_biUnion.1 hw
      rw [mem_filter_univ, hS.1 hiw]
      exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi)

/-! ### The Moore bounds -/

/-- **The Moore bound for odd girth.** A graph without cycles of length at most `2 k`, in which all
degrees are at least `δ`, has at least `1 + δ ∑_{i<k} (δ - 1)^i` vertices.
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.3, p. 366.) -/
theorem one_add_mul_sum_le_card_of_lt_egirth [Nonempty V] {k δ : ℕ}
    (hk : ((2 * k : ℕ) : ℕ∞) < G.egirth) (hδ : ∀ v, δ ≤ G.degree v) :
    1 + δ * ∑ i ∈ range k, (δ - 1) ^ i ≤ Fintype.card V := by
  classical
  rcases Nat.eq_zero_or_pos δ with rfl | hδ0
  · simpa using Nat.succ_le_of_lt (Fintype.card_pos (α := V))
  obtain ⟨u⟩ := ‹Nonempty V›
  refine (one_add_mul_sum_le_card_ball u hk (hδ u) (e := δ - 1) fun w _ _ => ?_).trans
    (card_le_univ _)
  rw [Nat.sub_add_cancel hδ0]
  exact hδ w

/-- **The Moore bound for even girth.** A graph with at least one vertex and without cycles of
length smaller than `2 k`, in which all degrees are at least `δ ≥ 1`, has at least
`2 ∑_{i<k} (δ - 1)^i` vertices.
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.3, p. 366.) -/
theorem two_mul_sum_le_card_of_le_egirth [Nonempty V] {k δ : ℕ}
    (hk : ((2 * k : ℕ) : ℕ∞) ≤ G.egirth) (hδ1 : 1 ≤ δ) (hδ : ∀ v, δ ≤ G.degree v) :
    2 * ∑ i ∈ range k, (δ - 1) ^ i ≤ Fintype.card V := by
  classical
  rcases k with _ | k
  · simp
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨v, huv⟩ := (G.degree_pos_iff_exists_adj u).1 (hδ1.trans (hδ u))
  -- the balls of radius `k` around the ends of an edge, after the deletion of the edge
  have key : ∀ {u v : V}, G.Adj u v → ∑ i ∈ range (k + 1), (δ - 1) ^ i ≤
      #{w | (G.deleteEdges {s(u, v)}).edist u w ≤ k} := by
    intro u v huv
    have hdeg : ∀ w, w ≠ v →
        G.degree w ≤ (G.deleteEdges {s(u, v)}).degree w + if w = u then 1 else 0 := by
      intro w hwv
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      split_ifs with hwu
      · rw [← card_singleton v]
        refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
        rw [mem_neighborFinset] at hx
        rw [mem_union, mem_neighborFinset, mem_singleton, deleteEdges_adj, Set.mem_singleton_iff]
        by_cases hxv : x = v
        · exact .inr hxv
        · refine .inl ⟨hx, fun h => ?_⟩
          rw [Sym2.eq_iff] at h
          rcases h with h | h
          exacts [hxv h.2, hwv h.1]
      · refine card_le_card fun x hx => ?_
        rw [mem_neighborFinset] at hx ⊢
        rw [deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨hx, fun h => ?_⟩
        rw [Sym2.eq_iff] at h
        rcases h with h | h
        exacts [hwu h.1, hwv h.1]
    have h1 := one_add_mul_sum_le_card_ball (G := G.deleteEdges {s(u, v)}) u (K := k)
      (d := δ - 1) (e := δ - 1)
      (lt_of_lt_of_le (lt_of_lt_of_le (by exact_mod_cast (by omega)) hk)
        (egirth_anti (deleteEdges_le _)))
      (by
        have := hdeg u huv.ne
        rw [ite_eq_left rfl] at this
        have := hδ u
        omega)
      (fun w hwu hwk => by
        have hwv : w ≠ v := by
          rintro rfl
          exact not_edist_le_of_deleteEdges huv
            (lt_of_lt_of_le (by exact_mod_cast (by omega)) hk) hwk.le
        have := hdeg w hwv
        rw [ite_eq_right hwu] at this
        have := hδ w
        omega)
    refine le_trans (le_of_eq ?_) h1
    rw [sum_range_succ', mul_sum, add_comm]
    simp only [pow_succ, pow_zero, mul_comm]
  have hdisj : Disjoint ({w | (G.deleteEdges {s(u, v)}).edist u w ≤ k} : Finset V)
      ({w | (G.deleteEdges {s(v, u)}).edist v w ≤ k} : Finset V) := by
    refine disjoint_left.2 fun w h1 h2 => ?_
    rw [mem_filter_univ] at h1 h2
    refine not_edist_le_of_deleteEdges huv (k := 2 * k)
      (lt_of_lt_of_le (by exact_mod_cast (by omega)) hk) ?_
    refine (SimpleGraph.edist_triangle (v := w)).trans ?_
    rw [Sym2.eq_swap (a := v), edist_comm] at h2
    calc _ ≤ (k : ℕ∞) + k := add_le_add h1 h2
      _ = _ := by push_cast; ring
  calc _ = ∑ i ∈ range (k + 1), (δ - 1) ^ i + ∑ i ∈ range (k + 1), (δ - 1) ^ i := two_mul _
    _ ≤ _ := add_le_add (key huv) (key huv.symm)
    _ = _ := (card_union_of_disjoint hdisj).symm
    _ ≤ _ := card_le_univ _

end TopComb.Girth
