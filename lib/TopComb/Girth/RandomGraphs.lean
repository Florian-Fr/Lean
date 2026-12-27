module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import TopComb.Girth.ExtremalNumber
import Mathlib.Data.Nat.Choose.Cast
import TopComb.Probability.BernoulliSamples

/-!
# Random graphs without short cycles

Choose a random set of edges of the complete graph with `n` vertices and delete every edge that lies
on a cycle of length at most `ℓ`. For a suitable probability most of the chosen edges remain.

## Main results

* `card_finsetWalkLength_le`: a graph with `n` vertices has at most `n^k` walks of length `k + 1`
  between two given vertices.
* `rpow_div_nine_le_maxEdges`: `n^(1 + 1 / (ℓ - 1)) / 9 ≤ maxEdges ℓ n` for `ℓ ≥ 3` and `n ≥ 2`.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Lemma 15.3.2.
* P. Erdős, *Graph theory and probability*, Canad. J. Math. 11 (1959).
-/

public section

open Finset SimpleGraph

namespace TopComb.Girth

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a graph with `n` vertices there are at most `n^k` walks of length `k + 1` between two given
vertices. -/
theorem card_finsetWalkLength_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (u v : V) :
    #(G.finsetWalkLength (k + 1) u v) ≤ Fintype.card V ^ k := by
  induction k generalizing u with
  | zero =>
    refine card_le_one.2 fun p hp q hq => ?_
    rw [mem_finsetWalkLength_iff] at hp hq
    match p, q, hp, hq with
    | .cons _ .nil, .cons _ .nil, _, _ => rfl
  | succ k ih =>
    rw [finsetWalkLength]
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (Fintype.card V ^ k) fun w _ => ?_).trans
      ?_)
    · rw [card_map]
      exact ih w.1
    · rw [smul_eq_mul, pow_succ', card_univ]
      exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)

/-- The edge `{u, v}` lies on a cycle of length at most `ℓ` with all other edges in `S`. -/
private def IsBad (ℓ : ℕ) (S : Finset (Sym2 V)) (u v : V) : Prop :=
  ∃ k ∈ range (ℓ - 2), ∃ w ∈ (⊤ : SimpleGraph V).finsetWalkLength (k + 2) u v,
    w.IsPath ∧ s(u, v) ∉ w.edges ∧ ∀ e ∈ w.edges, e ∈ S

private theorem IsBad.symm {ℓ : ℕ} {S : Finset (Sym2 V)} {u v : V} (h : IsBad ℓ S u v) :
    IsBad ℓ S v u := by
  obtain ⟨k, hk, w, hw, h1, h2, h3⟩ := h
  refine ⟨k, hk, w.reverse, ?_, h1.reverse, ?_, ?_⟩
  · rw [mem_finsetWalkLength_iff] at hw ⊢
    rw [Walk.length_reverse, hw]
  · rwa [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
  · simpa only [Walk.edges_reverse, List.mem_reverse] using h3

/-- The probability that an edge is chosen and lies on a chosen cycle of length at most `ℓ`. -/
private theorem prob_isBad_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ℓ : ℕ) {u v : V} (huv : u ≠ v) :
    FiniteSample.bernoulliProb p (⊤ : SimpleGraph V).edgeFinset
        (fun S => s(u, v) ∈ S ∧ IsBad ℓ S u v) ≤
      ∑ k ∈ range (ℓ - 2), (Fintype.card V : ℝ) ^ (k + 1) * p ^ (k + 3) := by
  let I : Finset (Σ _ : ℕ, (⊤ : SimpleGraph V).Walk u v) :=
    (range (ℓ - 2)).sigma fun k => (⊤ : SimpleGraph V).finsetWalkLength (k + 2) u v
  let P : (Σ _ : ℕ, (⊤ : SimpleGraph V).Walk u v) → Finset (Sym2 V) → Prop := fun i S =>
    (i.2.IsPath ∧ s(u, v) ∉ i.2.edges) ∧ insert s(u, v) i.2.edges.toFinset ⊆ S
  have h1 : FiniteSample.bernoulliProb p (⊤ : SimpleGraph V).edgeFinset
      (fun S => s(u, v) ∈ S ∧ IsBad ℓ S u v) ≤
      FiniteSample.bernoulliProb p (⊤ : SimpleGraph V).edgeFinset (fun S => ∃ i ∈ I, P i S) := by
    refine FiniteSample.bernoulliProb_mono hp hp1 fun S _ h => ?_
    obtain ⟨h0, k, hk, w, hw, h1, h2, h3⟩ := h
    refine ⟨⟨k, w⟩, mem_sigma.2 ⟨hk, hw⟩, ⟨h1, h2⟩, insert_subset h0 fun e he => h3 e ?_⟩
    exact List.mem_toFinset.1 he
  refine h1.trans ((FiniteSample.bernoulliProb_exists_le hp hp1 _ I P).trans ?_)
  rw [sum_sigma]
  refine sum_le_sum fun k _ => ?_
  have h2 : ∀ w ∈ (⊤ : SimpleGraph V).finsetWalkLength (k + 2) u v,
      FiniteSample.bernoulliProb p (⊤ : SimpleGraph V).edgeFinset (P ⟨k, w⟩) ≤ p ^ (k + 3) := by
    intro w hw
    rw [mem_finsetWalkLength_iff] at hw
    by_cases hgood : w.IsPath ∧ s(u, v) ∉ w.edges
    · have hcard : #(insert s(u, v) w.edges.toFinset) = k + 3 := by
        rw [card_insert_of_notMem (by simpa using hgood.2),
          List.toFinset_card_of_nodup hgood.1.isTrail.edges_nodup, Walk.length_edges, hw]
      rw [← hcard, ← FiniteSample.bernoulliProb_subset (V := (⊤ : SimpleGraph V).edgeFinset)]
      · exact FiniteSample.bernoulliProb_mono hp hp1 fun S _ h => h.2
      · refine insert_subset (by simpa using huv) fun e he => ?_
        rw [mem_edgeFinset]
        exact w.edges_subset_edgeSet (List.mem_toFinset.1 he)
    · refine le_trans (le_of_eq ?_) (pow_nonneg hp _)
      rw [← FiniteSample.bernoulliMean_const p (⊤ : SimpleGraph V).edgeFinset 0]
      refine FiniteSample.bernoulliMean_congr fun S _ => ite_eq_right fun h => hgood h.1
  refine (sum_le_card_nsmul _ _ _ h2).trans ?_
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast card_finsetWalkLength_le (⊤ : SimpleGraph V) (k + 1) u v

/-- The chosen edges that lie on no cycle of length at most `ℓ` of chosen edges form a graph without
such cycles. -/
private theorem lt_egirth_of_not_isBad (ℓ : ℕ) (S : Finset (Sym2 V)) {H : SimpleGraph V}
    (hH : ∀ u v, H.Adj u v → s(u, v) ∈ S ∧ ¬IsBad ℓ S u v) : (ℓ : ℕ∞) < H.egirth := by
  have h0 : (ℓ : ℕ∞) < (ℓ + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self _
  refine lt_of_lt_of_le h0 (le_egirth.2 fun u w hw => ?_)
  by_contra hlt
  have hlen : w.length ≤ ℓ := by
    have : ¬ℓ + 1 ≤ w.length := fun h => hlt (by exact_mod_cast h)
    omega
  have h3 := hw.three_le_length
  cases w with
  | nil => simp at h3
  | cons h p =>
    rename_i v
    obtain ⟨hp, hnot⟩ := (Walk.cons_isCycle_iff p h).1 hw
    rw [Walk.length_cons] at hlen h3
    refine (hH v u h.symm).2 ⟨p.length - 2, mem_range.2 (by omega), p.mapLe le_top, ?_,
      hp.mapLe le_top, ?_, ?_⟩
    · rw [mem_finsetWalkLength_iff, Walk.length_map]
      omega
    · rwa [Walk.edges_mapLe_eq_edges, Sym2.eq_swap]
    · rw [Walk.edges_mapLe_eq_edges]
      intro e he
      have := p.edges_subset_edgeSet he
      induction e with | _ x y
      exact (hH x y this).1

/-- **The deletion method.** For every probability `p` there is a graph without cycles of length at
most `ℓ` whose number of edges is at least the expected number of the chosen edges that lie on no
chosen cycle of length at most `ℓ`. -/
private theorem choose_mul_le_maxEdges {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ℓ n : ℕ) :
    (n.choose 2 : ℝ) * (p - ∑ k ∈ range (ℓ - 2), (n : ℝ) ^ (k + 1) * p ^ (k + 3)) ≤
      maxEdges ℓ n := by
  classical
  let E : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let bad : Finset (Sym2 (Fin n)) → Sym2 (Fin n) → Prop := fun S e =>
    ∃ u v, e = s(u, v) ∧ IsBad ℓ S u v
  have hbad : ∀ S u v, bad S s(u, v) → IsBad ℓ S u v := by
    rintro S u v ⟨x, y, hxy, h⟩
    rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h, h.symm]
  obtain ⟨S, -, hS⟩ := FiniteSample.exists_bernoulliMean_le hp hp1 E
    fun S => (#{e ∈ E | e ∈ S ∧ ¬bad S e} : ℝ)
  rw [FiniteSample.bernoulliMean_card_filter] at hS
  have h1 : ∀ e ∈ E, p - ∑ k ∈ range (ℓ - 2), (n : ℝ) ^ (k + 1) * p ^ (k + 3) ≤
      FiniteSample.bernoulliProb p E fun S => e ∈ S ∧ ¬bad S e := by
    intro e he
    induction e with | _ u v
    have huv : u ≠ v := by simpa [E] using he
    have h2 := prob_isBad_le hp hp1 ℓ huv
    rw [Fintype.card_fin] at h2
    have h3 : p = FiniteSample.bernoulliProb p E fun S => s(u, v) ∈ S := by
      have := FiniteSample.bernoulliProb_subset (singleton_subset_iff.2 he) p
      simpa using this.symm
    have h4 : (FiniteSample.bernoulliProb p E fun S => s(u, v) ∈ S) ≤
        (FiniteSample.bernoulliProb p E fun S => s(u, v) ∈ S ∧ ¬bad S s(u, v)) +
          FiniteSample.bernoulliProb p E fun S => s(u, v) ∈ S ∧ IsBad ℓ S u v := by
      simp only [FiniteSample.bernoulliProb]
      rw [← FiniteSample.bernoulliMean_add]
      refine FiniteSample.bernoulliMean_mono hp hp1 fun S _ => ?_
      by_cases h5 : s(u, v) ∈ S
      · by_cases h6 : bad S s(u, v)
        · simp [h5, h6, hbad S u v h6]
        · by_cases h7 : IsBad ℓ S u v <;> simp [h5, h6, h7]
      · simp [h5]
    linarith
  let H : SimpleGraph (Fin n) := fromEdgeSet {e | e ∈ S ∧ ¬bad S e}
  have hH : (ℓ : ℕ∞) < H.egirth := lt_egirth_of_not_isBad ℓ S fun u v huv => by
    rw [fromEdgeSet_adj, Set.mem_ofPred_eq] at huv
    exact ⟨huv.1.1, fun h => huv.1.2 ⟨u, v, rfl, h⟩⟩
  have h2 : #{e ∈ E | e ∈ S ∧ ¬bad S e} ≤ H.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun e he => ?_) (Set.toFinite _)
    rw [mem_coe, mem_filter] at he
    rw [edgeSet_fromEdgeSet]
    exact ⟨he.2, by simpa [E] using he.1⟩
  have h3 : #E = n.choose 2 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  calc (n.choose 2 : ℝ) * _ = ∑ _e ∈ E,
        (p - ∑ k ∈ range (ℓ - 2), (n : ℝ) ^ (k + 1) * p ^ (k + 3)) := by
        rw [sum_const, nsmul_eq_mul, h3]
    _ ≤ _ := (sum_le_sum h1).trans hS
    _ ≤ _ := by exact_mod_cast h2.trans (maxEdges_le_iff.1 le_rfl H hH)

/-- **The probabilistic lower bound.** For `ℓ ≥ 3` and `n ≥ 2` there is a graph with `n` vertices,
at least `n^(1 + 1 / (ℓ - 1)) / 9` edges and without cycles of length at most `ℓ`.
(J. Matoušek, *Lectures on Discrete Geometry*, Lemma 15.3.2.) -/
theorem rpow_div_nine_le_maxEdges {ℓ n : ℕ} (hℓ : 3 ≤ ℓ) (hn : 2 ≤ n) :
    1 / 9 * (n : ℝ) ^ (1 + 1 / ((ℓ : ℝ) - 1)) ≤ maxEdges ℓ n := by
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set s : ℝ := (n : ℝ) ^ (1 / ((ℓ : ℝ) - 1)) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hn0 _
  have hsn : s ^ (ℓ - 1) = n := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, Nat.cast_sub (by omega), Nat.cast_one,
      one_div_mul_cancel hℓ0.ne', Real.rpow_one]
  rw [Real.rpow_add hn0, Real.rpow_one, ← hs]
  rcases lt_or_ge s 4 with hs4 | hs4
  · have h1 : (n : ℝ) - 1 ≤ maxEdges ℓ n := by
      have := sub_one_le_maxEdges ℓ n
      rw [sub_le_iff_le_add]
      exact_mod_cast Nat.sub_le_iff_le_add.1 this
    nlinarith
  · have hs1 : (1 : ℝ) ≤ s := by linarith
    have hsn2 : s ^ 2 ≤ n := hsn ▸ pow_le_pow_right₀ hs1 (by omega)
    have hn16 : (16 : ℝ) ≤ n := by nlinarith
    set p : ℝ := s / (2 * n) with hp
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      rw [hp, div_le_one (by positivity)]
      nlinarith
    refine le_trans ?_ (choose_mul_le_maxEdges hp0 hp1 ℓ n)
    -- the sum of the probabilities of the cycles
    have hsum : ∀ m, ∑ k ∈ range m, (s / 2) ^ (k + 3) ≤ 2 * (s / 2) ^ (m + 2) := by
      intro m
      induction m with
      | zero => simp only [range_zero, sum_empty]; positivity
      | succ m ih =>
        rw [sum_range_succ, show m + 1 + 2 = m + 3 by ring]
        have h1 : 2 * (s / 2) ^ (m + 2) ≤ (s / 2) ^ (m + 3) := by
          rw [pow_succ (s / 2) (m + 2), mul_comm]
          gcongr
          linarith
        linarith
    have h2 : ∑ k ∈ range (ℓ - 2), (n : ℝ) ^ (k + 1) * p ^ (k + 3) ≤ s / (4 * n) := by
      have h3 : ∀ k ∈ range (ℓ - 2), (n : ℝ) ^ (k + 1) * p ^ (k + 3) =
          (s / 2) ^ (k + 3) / n ^ 2 := by
        intro k _
        rw [hp, show s / (2 * (n : ℝ)) = s / 2 / n by field_simp, div_pow (s / 2) (n : ℝ)]
        field_simp
        ring
      rw [sum_congr rfl h3, ← sum_div]
      have h4 := hsum (ℓ - 2)
      rw [show ℓ - 2 + 2 = ℓ by omega] at h4
      have h5 : (s / 2) ^ ℓ ≤ n * s / 8 := by
        have h6 : (8 : ℝ) ≤ 2 ^ ℓ := by
          calc (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ _ := pow_le_pow_right₀ one_le_two hℓ
        rw [div_pow, show s ^ ℓ = n * s by rw [← hsn, ← pow_succ]; congr 1; omega]
        gcongr
      calc _ ≤ 2 * (n * s / 8) / (n : ℝ) ^ 2 := by gcongr; linarith
        _ = _ := by field_simp; ring
    have h3 : (n.choose 2 : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
    calc 1 / 9 * (n * s) ≤ (n - 1) * s / 8 := by nlinarith
      _ = n * (n - 1) / 2 * (s / (2 * n) - s / (4 * n)) := by field_simp; ring
      _ ≤ _ := by
        rw [h3]
        have : (0 : ℝ) ≤ n * (n - 1) / 2 := by nlinarith
        gcongr

end TopComb.Girth
