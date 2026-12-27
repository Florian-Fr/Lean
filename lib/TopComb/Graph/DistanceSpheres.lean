module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Distances in a graph, its connectivity and its degrees

Two bounds that come from counting the vertices at distance `1, 2, …` from a vertex.

* `SimpleGraph.IsVertexConnected.mul_dist_sub_one_add_two_le_card`: in a `k`-connected graph with
  `N` vertices, two different vertices at distance `D` satisfy `k (D - 1) + 2 ≤ N`, because each of
  the sets of the vertices at distance `1, …, D - 1` separates them.
* `SimpleGraph.card_le_two_mul_add_one`: a connected graph of maximal degree at most two, in which
  all vertices are at distance at most `D` from one of them, has at most `2 D + 1` vertices.

For a cycle with `N` vertices both bounds together show that the diameter is `⌊N / 2⌋`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- A walk that avoids the vertices at distance `i` from `u` stays at distance less than `i`. -/
private theorem dist_lt_of_walk {i : ℕ} {S : Set V} (hS : ∀ w ∈ S, G.dist u w ≠ i) {a b : S}
    (p : (G.induce S).Walk a b) (ha : G.dist u a < i) : G.dist u b < i := by
  induction p with
  | nil => exact ha
  | @cons a c b hac p ih =>
    refine ih ?_
    have h1 : G.Adj a c := hac
    have h2 := hS c c.2
    rcases h1.diff_dist_adj (u := u) with h | h | h <;> omega

/-- **Distances and connectivity**: in a `k`-connected graph with `N` vertices, two different
vertices at distance `D` satisfy `k (D - 1) + 2 ≤ N`. -/
theorem IsVertexConnected.mul_dist_sub_one_add_two_le_card [Finite V] {k : ℕ}
    (hG : G.IsVertexConnected k) (hr : G.Reachable u v) (huv : u ≠ v) :
    k * (G.dist u v - 1) + 2 ≤ Nat.card V := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨m, hm⟩ : ∃ m, G.dist u v = m + 1 := ⟨G.dist u v - 1, by
    have := hr.pos_dist_of_ne huv
    omega⟩
  let f : ℕ → ℕ := fun i => #{w | G.dist u w = i}
  have h0 : 1 ≤ f 0 := card_pos.2 ⟨u, by simp⟩
  have h1 : 1 ≤ f (m + 1) := card_pos.2 ⟨v, by simp [hm]⟩
  have hk : ∀ i < m, k ≤ f (i + 1) := fun i hi => by
    by_contra! hlt
    let S : Set V := {w | G.dist u w = i + 1}
    have hS : S.encard < k := by
      have : S = (({w | G.dist u w = i + 1} : Finset V) : Set V) := by ext; simp [S]
      rw [this, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hlt
    have huS : u ∈ Sᶜ := by simp [S]
    have hvS : v ∈ Sᶜ := by
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, hm]
      omega
    obtain ⟨p⟩ := (isVertexConnected_iff.1 hG).2 hS ⟨u, huS⟩ ⟨v, hvS⟩
    have h := dist_lt_of_walk (u := u) (i := i + 1) (fun w hw => hw) p (by simp)
    simp only [hm] at h
    omega
  have hsum : ∑ i ∈ range (m + 2), f i ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card, ← card_univ]
    simp only [f]
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  rw [sum_range_succ, sum_range_succ'] at hsum
  have h2 : ∑ _i ∈ range m, k ≤ ∑ i ∈ range m, f (i + 1) :=
    sum_le_sum fun i hi => hk i (mem_range.1 hi)
  rw [sum_const, card_range, smul_eq_mul, mul_comm] at h2
  rw [hm, Nat.add_sub_cancel]
  omega

/-- A vertex at distance `i + 1` from `u` has a neighbor at distance `i`. -/
theorem exists_adj_dist_eq {i : ℕ} (h : G.dist u v = i + 1) : ∃ w, G.Adj w v ∧ G.dist u w = i := by
  obtain ⟨p, hp⟩ := exists_walk_of_dist_ne_zero (by rw [h]; exact i.succ_ne_zero)
  rw [h] at hp
  obtain ⟨r, hr⟩ : ∃ r : G.Walk v u, r.length = i + 1 :=
    ⟨p.reverse, by rw [Walk.length_reverse, hp]⟩
  cases r with
  | nil => simp at hr
  | @cons _ w _ hvw q =>
    rw [Walk.length_cons] at hr
    refine ⟨w, hvw.symm, ?_⟩
    have h1 : G.dist u w ≤ i := by
      have := dist_le q.reverse
      rw [Walk.length_reverse] at this
      omega
    rcases hvw.symm.diff_dist_adj (u := u) with h2 | h2 | h2 <;> omega

/-- **Distances and degrees**: let the degrees of a graph be at most two, and let all vertices be
reachable from `u`, at distance at most `D`. Then the graph has at most `2 D + 1` vertices. -/
theorem card_le_two_mul_add_one [Finite V] (hdeg : ∀ w, (G.neighborSet w).ncard ≤ 2) {D : ℕ}
    (hr : ∀ w, G.Reachable u w) (hD : ∀ w, G.dist u w ≤ D) : Nat.card V ≤ 2 * D + 1 := by
  classical
  have := Fintype.ofFinite V
  let f : ℕ → ℕ := fun i => #{w | G.dist u w = i}
  have h0 : f 0 ≤ 1 := card_le_one.2 fun a ha b hb => by
    have key : ∀ w ∈ ({w | G.dist u w = 0} : Finset V), u = w := fun w hw =>
      (hr w).dist_eq_zero_iff.1 (mem_filter.1 hw).2
    rw [← key a ha, ← key b hb]
  have h1 : ∀ i, f (i + 1) ≤ 2 := by
    intro i
    induction i with
    | zero =>
      have h : (({w | G.dist u w = 0 + 1} : Finset V) : Set V) = G.neighborSet u := by
        ext w
        simp
      change #{w | G.dist u w = 0 + 1} ≤ 2
      rw [← Set.ncard_coe_finset, h]
      exact hdeg u
    | succ i ih =>
      refine le_trans ?_ ih
      choose! π hπ hπd using fun w (hw : G.dist u w = i + 1 + 1) => exists_adj_dist_eq hw
      refine card_le_card_of_injOn π (fun w hw => ?_) fun w hw w' hw' hww => ?_
      · simpa using hπd w (by simpa using hw)
      · have hw : G.dist u w = i + 1 + 1 := by simpa using hw
        have hw' : G.dist u w' = i + 1 + 1 := by simpa using hw'
        by_contra hne
        obtain ⟨y, hy, hyd⟩ := exists_adj_dist_eq (hπd w hw)
        have h3 : ({y, w, w'} : Finset V).card = 3 := by
          refine card_eq_three.2 ⟨y, w, w', ?_, ?_, hne, rfl⟩ <;> rintro rfl <;> omega
        have h4 : (({y, w, w'} : Finset V) : Set V) ⊆ G.neighborSet (π w) := by
          intro z hz
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact hy.symm
          · exact hπ _ hw
          · exact hww ▸ hπ _ hw'
        have h5 := Set.ncard_le_ncard h4
        rw [Set.ncard_coe_finset, h3] at h5
        exact absurd (h5.trans (hdeg _)) (by norm_num)
  have hsum : ∑ i ∈ range (D + 1), f i = Nat.card V := by
    rw [Nat.card_eq_fintype_card, ← card_univ]
    simp only [f]
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
    exact fun w _ => mem_range.2 (Nat.lt_succ_of_le (hD w))
  rw [sum_range_succ'] at hsum
  have h2 : ∑ i ∈ range D, f (i + 1) ≤ ∑ _i ∈ range D, 2 := sum_le_sum fun i _ => h1 i
  rw [sum_const, card_range, smul_eq_mul, mul_comm] at h2
  omega

end SimpleGraph
