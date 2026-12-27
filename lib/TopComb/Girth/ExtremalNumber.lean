module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TopComb.Girth.MooreBound
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import TopComb.Probability.BernoulliSamples

/-!
# The number of edges of graphs without short cycles

Let `maxEdges ℓ n` be the largest number of edges of a simple graph with `n` vertices and without
cycles of length at most `ℓ`.

## Main results

* `ncard_edgeSet_le_maxEdges`, `exists_ncard_edgeSet_eq_maxEdges`: the defining properties, for
  graphs on arbitrary sets with at most `n` elements.
* `maxEdges_two`, `maxEdges_three`: the values `n (n - 1) / 2` and `⌊n / 2⌋ ⌈n / 2⌉`.
* `exists_coloring_bool_ncard_le`: every finite graph has a bipartite subgraph with at least half of
  the edges; `maxEdges_two_mul_le`: `maxEdges (2 k) n ≤ 2 maxEdges (2 k + 1) n`.
* `maxEdges_le`: `maxEdges ℓ n ≤ n^(1 + 1 / ⌊ℓ / 2⌋) + n`.
* `sub_one_le_maxEdges`: trees give `n - 1 ≤ maxEdges ℓ n`.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.3 and Lemma 15.3.1.
-/

public section

open Finset SimpleGraph

namespace TopComb.Girth

/-- The largest number of edges of a simple graph with `n` vertices and without cycles of length at
most `ℓ`. -/
noncomputable def maxEdges (ℓ n : ℕ) : ℕ :=
  sSup {m | ∃ G : SimpleGraph (Fin n), (ℓ : ℕ∞) < G.egirth ∧ G.edgeSet.ncard = m}

/-! ### Defining properties -/

section Basic

variable {ℓ n : ℕ}

private theorem bddAbove_maxEdges (ℓ n : ℕ) :
    BddAbove {m | ∃ G : SimpleGraph (Fin n), (ℓ : ℕ∞) < G.egirth ∧ G.edgeSet.ncard = m} :=
  ((Set.finite_range fun G : SimpleGraph (Fin n) => G.edgeSet.ncard).subset (by
    rintro _ ⟨G, _, h⟩
    exact ⟨G, h⟩)).bddAbove

/-- The maximum is attained. -/
theorem exists_ncard_edgeSet_eq_maxEdges (ℓ n : ℕ) :
    ∃ G : SimpleGraph (Fin n), (ℓ : ℕ∞) < G.egirth ∧ G.edgeSet.ncard = maxEdges ℓ n :=
  Nat.sSup_mem (s := {m | ∃ G : SimpleGraph (Fin n), (ℓ : ℕ∞) < G.egirth ∧ G.edgeSet.ncard = m})
    ⟨_, ⊥, by simp, rfl⟩ (bddAbove_maxEdges ℓ n)

theorem maxEdges_le_iff {b : ℕ} : maxEdges ℓ n ≤ b ↔
    ∀ G : SimpleGraph (Fin n), (ℓ : ℕ∞) < G.egirth → G.edgeSet.ncard ≤ b := by
  refine ⟨fun h G hG => (le_csSup (bddAbove_maxEdges ℓ n) ⟨G, hG, rfl⟩).trans h, fun h => ?_⟩
  obtain ⟨G, hG, hm⟩ := exists_ncard_edgeSet_eq_maxEdges ℓ n
  exact hm ▸ h G hG

/-- Isolated vertices do not create cycles. -/
theorem egirth_le_egirth_map {V W : Type*} (G : SimpleGraph V) (f : V ↪ W) :
    G.egirth ≤ (G.map f).egirth := by
  refine le_egirth.2 fun a w hw => ?_
  have hs : ∀ x ∈ w.support, x ∈ Set.range f := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hw.not_nil).1 hx
    induction e with | _ y z
    obtain ⟨y', z', -, rfl, rfl⟩ := (G.map_adj f _ _).1 (w.edges_subset_edgeSet he)
    rcases Sym2.mem_iff.1 hxe with rfl | rfl <;> exact ⟨_, rfl⟩
  let φ : (G.map f).induce (Set.range f) →g G := ⟨fun x => x.2.choose, fun {x y} hxy => by
    obtain ⟨x', y', h, hx, hy⟩ := (G.map_adj f _ _).1 (induce_adj.1 hxy)
    rwa [← f.injective (hx.trans x.2.choose_spec.symm),
      ← f.injective (hy.trans y.2.choose_spec.symm)]⟩
  have hφ : Function.Injective φ := fun x y h => Subtype.ext <| by
    rw [← x.2.choose_spec, ← y.2.choose_spec]
    exact congrArg f h
  have h1 := ((Walk.isCycle_induce (hc := hs)).2 hw).map hφ |>.egirth_le_length
  simpa using h1

/-- **The number of edges is at most `maxEdges ℓ n`** for every graph without cycles of length at
most `ℓ` on a set with at most `n` elements. -/
theorem ncard_edgeSet_le_maxEdges {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : (ℓ : ℕ∞) < G.egirth) (hn : Fintype.card V ≤ n) : G.edgeSet.ncard ≤ maxEdges ℓ n := by
  obtain ⟨f⟩ : Nonempty (V ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
  rw [← Set.ncard_image_of_injective G.edgeSet f.sym2Map.injective, ← edgeSet_map]
  exact maxEdges_le_iff.1 le_rfl _ (hG.trans_le (egirth_le_egirth_map G f))

theorem maxEdges_mono {n' : ℕ} (h : n ≤ n') : maxEdges ℓ n ≤ maxEdges ℓ n' :=
  maxEdges_le_iff.2 fun G hG => ncard_edgeSet_le_maxEdges G hG (by simpa using h)

theorem maxEdges_anti {ℓ' : ℕ} (h : ℓ ≤ ℓ') : maxEdges ℓ' n ≤ maxEdges ℓ n :=
  maxEdges_le_iff.2 fun _ hG => maxEdges_le_iff.1 le_rfl _
    (lt_of_le_of_lt (by exact_mod_cast h) hG)

/-- A tree with `n` vertices has `n - 1` edges and no cycles. -/
theorem sub_one_le_maxEdges (ℓ n : ℕ) : n - 1 ≤ maxEdges ℓ n := by
  rcases n with _ | n
  · simp
  obtain ⟨T, -, hT⟩ := (connected_top (V := Fin (n + 1))).exists_isTree_le
  have h := hT.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  rw [Nat.add_sub_cancel]
  refine (Nat.succ_injective h).ge.trans (maxEdges_le_iff.1 le_rfl T ?_)
  rw [hT.isAcyclic.egirth_eq_top]
  exact ENat.natCast_lt_top ℓ

end Basic

/-! ### Cycles of length at most two and three -/

/-- A simple graph has no cycles of length at most `2`, so `maxEdges 2 n = n (n - 1) / 2`.
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.3, p. 362.) -/
theorem maxEdges_two (n : ℕ) : maxEdges 2 n = n.choose 2 := by
  classical
  refine le_antisymm (maxEdges_le_iff.2 fun G _ => ?_) ?_
  · rw [← coe_edgeFinset, Set.ncard_coe_finset]
    simpa using G.card_edgeFinset_le_card_choose_two
  · have h := maxEdges_le_iff.1 (le_refl (maxEdges 2 n)) ⊤
      (lt_of_lt_of_le (by norm_num) three_le_egirth)
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two] at h
    simpa using h

/-- A graph has no cycles of length at most `3` if and only if it has no triangle. -/
theorem three_lt_egirth_iff {V : Type*} {G : SimpleGraph V} :
    ((3 : ℕ) : ℕ∞) < G.egirth ↔ G.CliqueFree 3 := by
  constructor
  · intro h s hs
    obtain ⟨a, w, hw, hw3⟩ := is3Clique_iff_exists_cycle_length_three.1 ⟨s, hs⟩
    exact absurd (hw3 ▸ hw.egirth_le_length) (not_le.2 h)
  · intro h
    have h34 : ((3 : ℕ) : ℕ∞) < (4 : ℕ) := by exact_mod_cast Nat.lt_succ_self 3
    refine lt_of_lt_of_le h34 (le_egirth.2 fun a w hw => ?_)
    have h3 := hw.three_le_length
    have h4 : w.length ≠ 3 := fun h4 => by
      obtain ⟨s, hs⟩ := is3Clique_iff_exists_cycle_length_three.2 ⟨a, w, hw, h4⟩
      exact h s hs
    exact_mod_cast (show 4 ≤ w.length by omega)

/-- **Triangle-free graphs** with `n` vertices have at most `⌊n / 2⌋ ⌈n / 2⌉` edges, and this number
is attained. (J. Matoušek, *Lectures on Discrete Geometry*, Section 15.3, p. 362.) -/
theorem maxEdges_three (n : ℕ) : maxEdges 3 n = (n / 2) * ((n + 1) / 2) := by
  classical
  have hval : n ^ 2 / 4 = (n / 2) * ((n + 1) / 2) := by
    obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
    · rw [show (2 * k) ^ 2 = 4 * (k * k) by ring, Nat.mul_div_cancel_left _ (by norm_num),
        show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
    · rw [show (2 * k + 1) ^ 2 = 1 + 4 * (k * (k + 1)) by ring,
        Nat.add_mul_div_left _ _ (by norm_num), show (2 * k + 1) / 2 = k by omega,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega]
      simp
  rw [← hval, ← turanNumber_two]
  refine le_antisymm (maxEdges_le_iff.2 fun G hG => ?_) ?_
  · rw [← coe_edgeFinset, Set.ncard_coe_finset]
    simpa using (three_lt_egirth_iff.1 hG).card_edgeFinset_le
  · have h := maxEdges_le_iff.1 (le_refl (maxEdges 3 n)) (turanGraph n 2)
      (three_lt_egirth_iff.2 (turanGraph_cliqueFree two_pos))
    rwa [← coe_edgeFinset, Set.ncard_coe_finset] at h

/-! ### Bipartite subgraphs -/

/-- In a graph with a colouring with two colours all cycles have even length. -/
theorem lt_egirth_of_coloring {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool) {k : ℕ}
    (h : ((2 * k : ℕ) : ℕ∞) < G.egirth) : ((2 * k + 1 : ℕ) : ℕ∞) < G.egirth := by
  have h0 : ((2 * k + 1 : ℕ) : ℕ∞) < (2 * k + 2 : ℕ) := by exact_mod_cast Nat.lt_succ_self _
  refine lt_of_lt_of_le h0 (le_egirth.2 fun a w hw => ?_)
  have h1 : 2 * k < w.length := by exact_mod_cast h.trans_le hw.egirth_le_length
  obtain ⟨j, hj⟩ : Even w.length := (c.even_length_iff_congr w).2 Iff.rfl
  exact_mod_cast (show 2 * k + 2 ≤ w.length by omega)

/-- **Bipartite subgraphs.** Every finite graph has a bipartite subgraph with at least half of the
edges. (J. Matoušek, *Lectures on Discrete Geometry*, Section 15.3, pp. 362–363.) -/
theorem exists_coloring_bool_ncard_le {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ H ≤ G, Nonempty (H.Coloring Bool) ∧ G.edgeSet.ncard ≤ 2 * H.edgeSet.ncard := by
  classical
  let cut : Finset V → Sym2 V → Prop := fun A e => ∃ u v, e = s(u, v) ∧ u ∈ A ∧ v ∉ A
  have hprob : ∀ e ∈ G.edgeFinset, FiniteSample.bernoulliProb (1 / 2) univ (cut · e) = 1 / 2 := by
    intro e he
    induction e with | _ u v
    rw [mem_edgeFinset, mem_edgeSet] at he
    have h1 : ∀ {u v : V}, u ≠ v → FiniteSample.bernoulliProb (1 / 2) univ
        (fun A => u ∈ A ∧ v ∉ A) = 1 / 4 := fun {u v} huv => by
      have := FiniteSample.bernoulliProb_subset_and_disjoint (V := (univ : Finset V))
        (subset_univ {u}) (subset_univ {v}) (by simpa using huv) (1 / 2)
      simp only [singleton_subset_iff, disjoint_singleton_left, card_singleton, pow_one] at this
      rw [this]
      norm_num
    have h2 := h1 he.ne
    have h3 := h1 he.ne.symm
    have h4 : FiniteSample.bernoulliProb (1 / 2) univ (cut · s(u, v)) =
        FiniteSample.bernoulliProb (1 / 2) univ (fun A => u ∈ A ∧ v ∉ A) +
          FiniteSample.bernoulliProb (1 / 2) univ (fun A => v ∈ A ∧ u ∉ A) := by
      simp only [FiniteSample.bernoulliProb]
      rw [← FiniteSample.bernoulliMean_add]
      refine FiniteSample.bernoulliMean_congr fun A _ => ?_
      have h5 : cut A s(u, v) ↔ (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A) := by
        constructor
        · rintro ⟨x, y, hxy, hx, hy⟩
          rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [.inl ⟨hx, hy⟩, .inr ⟨hx, hy⟩]
        · rintro (h | h)
          exacts [⟨u, v, rfl, h.1, h.2⟩, ⟨v, u, Sym2.eq_swap, h.1, h.2⟩]
      by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [h5, hu, hv]
    rw [h4, h2, h3]
    norm_num
  obtain ⟨A, -, hA⟩ := FiniteSample.exists_bernoulliMean_le (p := 1 / 2) (by norm_num) (by norm_num)
    univ fun A : Finset V => (#{e ∈ G.edgeFinset | cut A e} : ℝ)
  rw [FiniteSample.bernoulliMean_card_filter, sum_congr rfl hprob, sum_const, nsmul_eq_mul] at hA
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ (u ∈ A ↔ v ∉ A)
      symm := ⟨fun u v h => ⟨h.1.symm, by tauto⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  refine ⟨H, fun u v h => h.1, ⟨Coloring.mk (fun v => decide (v ∈ A)) fun {u v} h => ?_⟩, ?_⟩
  · intro h'
    have h1 := h.2
    rw [decide_eq_decide] at h'
    tauto
  · have h1 : (({e ∈ G.edgeFinset | cut A e} : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ H.edgeSet := by
      intro e he
      rw [mem_coe, mem_filter, mem_edgeFinset] at he
      obtain ⟨h1, u, v, rfl, hu, hv⟩ := he
      exact ⟨h1, by simp [hu, hv]⟩
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h2
    rw [← coe_edgeFinset G, Set.ncard_coe_finset]
    have h3 : (#({e ∈ G.edgeFinset | cut A e} : Finset (Sym2 V)) : ℝ) ≤ H.edgeSet.ncard := by
      exact_mod_cast h2
    have h4 : (#G.edgeFinset : ℝ) ≤ 2 * H.edgeSet.ncard := by linarith
    exact_mod_cast h4

/-- **Even and odd lengths.** The numbers `maxEdges (2 k) n` and `maxEdges (2 k + 1) n` differ at
most by the factor `2`.
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.3, pp. 362–363.) -/
theorem maxEdges_two_mul_le (k n : ℕ) : maxEdges (2 * k) n ≤ 2 * maxEdges (2 * k + 1) n := by
  refine maxEdges_le_iff.2 fun G hG => ?_
  obtain ⟨H, hle, ⟨c⟩, hH⟩ := exists_coloring_bool_ncard_le G
  exact hH.trans (Nat.mul_le_mul_left _ (maxEdges_le_iff.1 le_rfl H
    (lt_egirth_of_coloring c (hG.trans_le (egirth_anti hle)))))

/-! ### The upper bound -/

/-- If every nonempty set `S` of vertices contains a vertex with at most `d` neighbours in `S`, then
the graph has at most `d n` edges. -/
theorem ncard_edgeSet_le_of_forall_exists {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℝ}
    (h : ∀ S : Finset V, S.Nonempty → ∃ a ∈ S, (#{v ∈ S | G.Adj a v} : ℝ) ≤ d) :
    (G.edgeSet.ncard : ℝ) ≤ d * Fintype.card V := by
  classical
  have key : ∀ (m : ℕ) (S : Finset V), #S = m →
      ∑ u ∈ S, (#{v ∈ S | G.Adj u v} : ℝ) ≤ 2 * (d * m) := by
    intro m
    induction m with
    | zero =>
      intro S hS
      rw [card_eq_zero.1 hS]
      simp
    | succ m ih =>
      intro S hS
      obtain ⟨a, ha, had⟩ := h S (card_pos.1 (by omega))
      have hcard : #(S.erase a) = m := by rw [card_erase_of_mem ha, hS]; rfl
      have h1 : ∀ u, (#{v ∈ S | G.Adj u v} : ℝ) =
          #{v ∈ S.erase a | G.Adj u v} + if G.Adj u a then 1 else 0 := fun u => by
        rw [← insert_erase ha, filter_insert, erase_insert_eq_erase, erase_idem]
        split_ifs
        · rw [card_insert_of_notMem (by simp)]
          push_cast
          rfl
        · simp
      have h2 : ∑ u ∈ S.erase a, (if G.Adj u a then (1 : ℝ) else 0) = #{v ∈ S | G.Adj a v} := by
        rw [sum_boole, h1 a]
        simp [G.adj_comm]
      rw [← add_sum_erase _ _ ha, sum_congr rfl fun u _ => h1 u, sum_add_distrib, h2]
      have h3 := ih _ hcard
      push_cast
      linarith
  have h1 := key _ univ rfl
  have h2 : ∑ u, (#{v | G.Adj u v} : ℝ) = 2 * G.edgeSet.ncard := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    have h3 := G.sum_degrees_eq_twice_card_edges
    have h4 : ∀ u, #{v | G.Adj u v} = G.degree u := fun u => by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    simp only [h4]
    exact_mod_cast h3
  rw [h2, card_univ] at h1
  linarith

/-- **The upper bound.** For `ℓ ≥ 2` a graph with `n` vertices and without cycles of length at most
`ℓ` has at most `n^(1 + 1 / ⌊ℓ / 2⌋) + n` edges.
(J. Matoušek, *Lectures on Discrete Geometry*, Lemma 15.3.1.) -/
theorem maxEdges_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (n : ℕ) :
    (maxEdges ℓ n : ℝ) ≤ (n : ℝ) ^ (1 + 1 / ((ℓ / 2 : ℕ) : ℝ)) + n := by
  classical
  obtain ⟨G, hG, hm⟩ := exists_ncard_edgeSet_eq_maxEdges ℓ n
  rw [← hm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : G.edgeSet = ∅ := Set.eq_empty_of_forall_notMem fun e => by
      induction e with | _ u v
      exact u.elim0
    rw [this, Set.ncard_empty, Nat.cast_zero, add_zero]
    exact Real.rpow_nonneg le_rfl _
  set k := ℓ / 2 with hk
  have hk1 : 1 ≤ k := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := (n : ℝ) ^ (1 / (k : ℝ)) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hn0.le _
  have htk : t ^ k = n := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, one_div_mul_cancel (by positivity),
      Real.rpow_one]
  have h1 := ncard_edgeSet_le_of_forall_exists G (d := t + 1) fun S hS => by
    by_contra! hcon
    have := hS.to_subtype
    -- the induced subgraph has a large minimum degree
    have hdeg : ∀ v : S, ⌊t⌋₊ + 2 ≤ (G.induce (S : Set (Fin n))).degree v := by
      intro v
      have h2 : ⌊t⌋₊ + 1 < #{w ∈ S | G.Adj v w} := by
        have h3 := (add_le_add_left (Nat.floor_le ht0) 1).trans_lt (hcon v v.2)
        exact_mod_cast h3
      refine h2.trans_le ?_
      rw [← card_neighborFinset_eq_degree]
      refine card_le_card_of_injOn (fun w => if hw : w ∈ S then ⟨w, hw⟩ else v) ?_ ?_
      · intro w hw
        rw [mem_coe, mem_filter] at hw
        simpa [hw.1] using hw.2
      · intro w hw x hx hwx
        rw [mem_coe, mem_filter] at hw hx
        simpa [hw.1, hx.1] using hwx
    have h2 := one_add_mul_sum_le_card_of_lt_egirth (G := G.induce (S : Set (Fin n))) (k := k)
      (lt_of_le_of_lt (by exact_mod_cast (by omega)) (hG.trans_le
        (IsContained.egirth_le ⟨Copy.induce G _⟩))) hdeg
    have h3 : (⌊t⌋₊ + 1) ^ k ≤ (⌊t⌋₊ + 2) * ∑ i ∈ range k, (⌊t⌋₊ + 2 - 1) ^ i := by
      obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [hj, pow_succ', show ⌊t⌋₊ + 2 - 1 = ⌊t⌋₊ + 1 by omega]
      exact Nat.mul_le_mul (by omega)
        (single_le_sum (f := fun i => (⌊t⌋₊ + 1) ^ i) (fun _ _ => Nat.zero_le _)
          (mem_range.2 j.lt_succ_self))
    have h4 : (n : ℝ) < ((⌊t⌋₊ + 1) ^ k : ℕ) := by
      rw [← htk]
      push_cast
      exact pow_lt_pow_left₀ (Nat.lt_floor_add_one t) ht0 (by omega)
    have h5 : n < (⌊t⌋₊ + 1) ^ k := by exact_mod_cast h4
    have h6 : Fintype.card (S : Set (Fin n)) ≤ n := by
      simpa using Fintype.card_subtype_le (α := Fin n) (· ∈ S)
    omega
  rw [Fintype.card_fin] at h1
  rw [Real.rpow_add hn0, Real.rpow_one]
  linarith

end TopComb.Girth
