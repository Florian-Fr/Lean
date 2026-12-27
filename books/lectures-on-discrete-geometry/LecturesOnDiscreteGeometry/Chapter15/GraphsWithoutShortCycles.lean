module

public import TopComb.Girth.ExtremalNumber
import TopComb.Girth.IncidenceGraphs
import TopComb.Girth.RandomGraphs

/-!
# Chapter 15: Graphs without short cycles

J. Matoušek, *Lectures on Discrete Geometry*, Section 15.3, pp. 362–367. The number `m(ℓ, n)` is
`TopComb.Girth.maxEdges ℓ n`, and `G.egirth` is the length of the shortest cycle of `G`, or `∞`.
-/

public section

open Finset SimpleGraph TopComb.Girth

namespace LecturesOnDiscreteGeometry

/-- **The number `m(ℓ, n)`** (p. 362): it is the largest number of edges of a graph with `n`
vertices in which every cycle has more than `ℓ` edges. It is increasing in `n` and decreasing in
`ℓ`. -/
theorem page_362_extremal_number (ℓ n : ℕ) :
    IsGreatest {m | ∃ G : SimpleGraph (Fin n), (∀ (v : Fin n) (c : G.Walk v v), c.IsCycle →
        ℓ < c.length) ∧ G.edgeSet.ncard = m} (maxEdges ℓ n) ∧
      (∀ n', n ≤ n' → maxEdges ℓ n ≤ maxEdges ℓ n') ∧
      ∀ ℓ', ℓ ≤ ℓ' → maxEdges ℓ' n ≤ maxEdges ℓ n := by
  have key : ∀ G : SimpleGraph (Fin n), (∀ (v : Fin n) (c : G.Walk v v), c.IsCycle →
      ℓ < c.length) ↔ (ℓ : ℕ∞) < G.egirth := by
    intro G
    constructor
    · intro h
      have h1 : (ℓ : ℕ∞) < (ℓ + 1 : ℕ) := by exact_mod_cast ℓ.lt_succ_self
      exact h1.trans_le (le_egirth.2 fun v c hc => by exact_mod_cast h v c hc)
    · intro h v c hc
      exact_mod_cast h.trans_le hc.egirth_le_length
  simp only [key]
  refine ⟨⟨exists_ncard_edgeSet_eq_maxEdges ℓ n, ?_⟩, fun _ => maxEdges_mono,
    fun _ => maxEdges_anti⟩
  rintro _ ⟨G, hG, rfl⟩
  exact maxEdges_le_iff.1 le_rfl G hG

/-- **All graphs and triangle-free graphs** (p. 362): `m(2, n) = n (n - 1) / 2` and
`m(3, n) = ⌊n / 2⌋ ⌈n / 2⌉`. -/
theorem page_362_two_three (n : ℕ) :
    maxEdges 2 n = n.choose 2 ∧ maxEdges 3 n = (n / 2) * ((n + 1) / 2) :=
  ⟨maxEdges_two n, maxEdges_three n⟩

/-- **Bipartite subgraphs** (pp. 362–363). Every finite graph has a bipartite subgraph with at least
half of the edges. A bipartite graph has no odd cycles, so `m(2 k + 1, n) ≥ m(2 k, n) / 2`. -/
theorem page_363_bipartite_subgraph :
    (∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      ∃ H ≤ G, H.IsBipartite ∧ G.edgeSet.ncard ≤ 2 * H.edgeSet.ncard) ∧
    ∀ k n : ℕ, (maxEdges (2 * k) n : ℝ) / 2 ≤ maxEdges (2 * k + 1) n := by
  refine ⟨fun G => ?_, fun k n => ?_⟩
  · obtain ⟨H, hle, ⟨c⟩, h⟩ := exists_coloring_bool_ncard_le G
    exact ⟨H, hle, by simpa using c.colorable, h⟩
  · have h : (maxEdges (2 * k) n : ℝ) ≤ 2 * maxEdges (2 * k + 1) n := by
      exact_mod_cast maxEdges_two_mul_le k n
    linarith

/-- **Lemma 15.3.1** (p. 363). For `ℓ ≥ 2` a graph with `n` vertices and without cycles of length at
most `ℓ` has at most `n^(1 + 1 / ⌊ℓ / 2⌋) + n` edges. -/
theorem lemma_15_3_1 {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (n : ℕ) :
    (maxEdges ℓ n : ℝ) ≤ (n : ℝ) ^ (1 + 1 / ((ℓ / 2 : ℕ) : ℝ)) + n := maxEdges_le hℓ n

/-- The upper bound of 15.3.1 without the second summand. -/
private theorem maxEdges_le_two_mul {ℓ k : ℕ} (hk : 1 ≤ k) (hℓ : ℓ / 2 = k) {n : ℕ} (hn : 2 ≤ n) :
    (maxEdges ℓ n : ℝ) ≤ 2 * (n : ℝ) ^ (1 + 1 / (k : ℝ)) := by
  have h := maxEdges_le (ℓ := ℓ) (by omega) n
  rw [hℓ] at h
  have h1 : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (1 + 1 / (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
      (le_add_of_nonneg_right (by positivity))
  rw [Real.rpow_one] at h1
  linarith

/-- **The order of `m(4, n)` and `m(5, n)`** (p. 363). For all `n ≥ 2` both numbers are between
`n^(3/2) / 32` and `2 n^(3/2)`. -/
theorem page_363_four_five {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (3 / 2 : ℝ) / 32 ≤ maxEdges 5 n ∧ maxEdges 5 n ≤ maxEdges 4 n ∧
      (maxEdges 4 n : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have h1 := rpow_div_le_maxEdges_five hn
  have h2 := maxEdges_le_two_mul (ℓ := 4) (k := 2) (by norm_num) rfl hn
  norm_num at h1 h2
  exact ⟨h1, maxEdges_anti (by norm_num), h2⟩

/-- **The order of `m(6, n)` and `m(7, n)`** (p. 363). For all `n ≥ 2` both numbers are between
`n^(4/3) / 64` and `2 n^(4/3)`. -/
theorem page_363_six_seven {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (4 / 3 : ℝ) / 64 ≤ maxEdges 7 n ∧ maxEdges 7 n ≤ maxEdges 6 n ∧
      (maxEdges 6 n : ℝ) ≤ 2 * (n : ℝ) ^ (4 / 3 : ℝ) := by
  have h1 := rpow_div_le_maxEdges_seven hn
  have h2 := maxEdges_le_two_mul (ℓ := 6) (k := 3) (by norm_num) rfl hn
  norm_num at h1 h2
  exact ⟨h1, maxEdges_anti (by norm_num), h2⟩

/-- **Lemma 15.3.2** (p. 364). For `ℓ ≥ 3` and `n ≥ 2` there is a graph with `n` vertices, at least
`n^(1 + 1 / (ℓ - 1)) / 9` edges and without cycles of length at most `ℓ`. -/
theorem lemma_15_3_2 {ℓ n : ℕ} (hℓ : 3 ≤ ℓ) (hn : 2 ≤ n) :
    1 / 9 * (n : ℝ) ^ (1 + 1 / ((ℓ : ℝ) - 1)) ≤ maxEdges ℓ n := rpow_div_nine_le_maxEdges hℓ hn

/-- **The Moore bounds** (pp. 366–367). Let `G` be a graph with at least one vertex in which all
degrees are at least `δ`. If the girth is at least `2 k + 1`, then `G` has at least
`1 + δ ∑_{i<k} (δ - 1)^i` vertices. If the girth is at least `2 k` and `δ ≥ 1`, then `G` has at
least `2 ∑_{i<k} (δ - 1)^i` vertices. -/
theorem page_366_moore_bounds {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k δ : ℕ} (hδ : ∀ v, δ ≤ G.degree v) :
    (((2 * k + 1 : ℕ) : ℕ∞) ≤ G.egirth →
      1 + δ * ∑ i ∈ range k, (δ - 1) ^ i ≤ Fintype.card V) ∧
    (((2 * k : ℕ) : ℕ∞) ≤ G.egirth → 1 ≤ δ →
      2 * ∑ i ∈ range k, (δ - 1) ^ i ≤ Fintype.card V) :=
  ⟨fun h => one_add_mul_sum_le_card_of_lt_egirth
      (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) h) hδ,
    fun h hδ1 => two_mul_sum_le_card_of_le_egirth h hδ1 hδ⟩

end LecturesOnDiscreteGeometry
