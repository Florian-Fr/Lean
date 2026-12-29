module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.LinearCombination
import TopComb.Probability.BernoulliBlocks

/-!
# Graphs in which `k` neighborhoods cover few vertices

`TopComb.Combinatorics.NeighborhoodCover` shows that a graph with `n` vertices and average degree
`c n` has `k` vertices whose neighborhoods together cover at least
`min (1 - (1 - c) ^ k) (√c) * n` vertices. This bound is optimal up to `o(n)`. The two examples
are those of the paper:

* `eventually_exists_random_cover_le`: a random graph with edge probability slightly larger than
  `c`, in which all unions of `k` neighborhoods have at most `(1 - (1 - c) ^ k + ε) n` vertices. The
  proof is a union bound over all `k`-tuples with the exponential tail bound
  `FiniteSample.bernoulliProb_le_card_filter_le`.
* `eventually_exists_clique_cover_le`: a clique with `⌈√c n⌉ + 1` vertices together with isolated
  vertices, in which any `k` neighborhoods have at most `(√c + ε) n` vertices.

## Main results

* `eventually_exists_card_biUnion_neighborFinset_le`: for `0 ≤ c < 1`, every `k` and `ε > 0`, and
  all large `n`, there is a graph with `n` vertices and average degree between `c n` and
  `c n + 2 / n` in which any `k` neighborhoods cover at most
  `(min (1 - (1 - c) ^ k) (√c) + ε) * n` vertices.

## References

* J. Pach, *How large part of a graph can be covered by the neighborhoods of k vertices?*,
  arXiv:2604.27639.
-/

public section

open Finset Filter Topology

namespace TopComb.NeighborhoodCover

open scoped Classical in
/-- **The clique**: a clique with `⌈√c n⌉ + 1` vertices together with isolated vertices has average
degree at least `c n`, and any `k` neighborhoods cover at most `(√c + ε) n` vertices. This is the
second example of the introduction of arXiv:2604.27639. -/
theorem eventually_exists_clique_cover_le {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), c * n ^ 2 ≤ ∑ v, (G.degree v : ℝ) ∧
      ∀ u : Fin k → Fin n, (#(univ.biUnion fun i => G.neighborFinset (u i)) : ℝ) ≤
        (√c + ε) * n := by
  have hr0 := Real.sqrt_nonneg c
  have hr1 : √c < 1 := by rwa [Real.sqrt_lt' one_pos, one_pow]
  have hsq : √c ^ 2 = c := Real.sq_sqrt hc
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hnat.eventually_ge_atTop (2 / ε), hnat.eventually_ge_atTop (2 / (1 - √c))]
    with n hn1 hn2
  rw [div_le_iff₀ (by linarith)] at hn1 hn2
  set m := ⌈√c * n⌉₊ + 1 with hm
  have hm1 : √c * n ≤ m - 1 := by rw [hm]; push_cast; linarith [Nat.le_ceil (√c * n)]
  have hm2 : (m : ℝ) ≤ √c * n + 2 := by
    rw [hm]; push_cast; linarith [Nat.ceil_lt_add_one (a := √c * n) (by positivity)]
  have hmn : m ≤ n := Nat.cast_le (α := ℝ).1 (hm2.trans (by linarith))
  set A : Finset (Fin n) := {x | x.1 < m} with hA
  have hAc : #A = m := by rw [hA, Fin.card_filter_val_lt, min_eq_right hmn]
  obtain ⟨G, hG⟩ : ∃ G : SimpleGraph (Fin n), ∀ a b, G.Adj a b ↔ a ≠ b ∧ a ∈ A ∧ b ∈ A :=
    ⟨{  Adj := fun a b => a ≠ b ∧ a ∈ A ∧ b ∈ A
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }, fun _ _ => Iff.rfl⟩
  refine ⟨G, ?_, fun u => ?_⟩
  · have hdeg : ∀ v ∈ A, (G.degree v : ℝ) = m - 1 := fun v hv => by
      have : G.neighborFinset v = A.erase v := by
        ext x; simp [hG, hv, eq_comm]
      rw [← G.card_neighborFinset_eq_degree, this, card_erase_of_mem hv, hAc, hm]
      simp
    have h1 : ∑ v ∈ A, (G.degree v : ℝ) = m * (m - 1) := by
      rw [sum_congr rfl hdeg, sum_const, hAc, nsmul_eq_mul]
    have h2 : ∑ v ∈ A, (G.degree v : ℝ) ≤ ∑ v, (G.degree v : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    have h3 : (√c * n) * (√c * n) ≤ m * (m - 1) :=
      mul_le_mul (by linarith) hm1 (by positivity) (Nat.cast_nonneg _)
    linear_combination h3 + h2 - h1 - n ^ 2 * hsq
  · have h1 : #(univ.biUnion fun i => G.neighborFinset (u i)) ≤ m := by
      rw [← hAc]
      exact card_le_card (biUnion_subset.2 fun i _ x hx =>
        ((hG _ _).1 ((G.mem_neighborFinset _ _).1 hx)).2.2)
    have h2 : (#(univ.biUnion fun i => G.neighborFinset (u i)) : ℝ) ≤ m := by exact_mod_cast h1
    linarith

/-- `(n ^ k + 1) e^{-b n} < 1` for large `n`. -/
private theorem eventually_pow_add_one_mul_exp_lt_one (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) ^ k + 1) * Real.exp (-(b * n)) < 1 := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k b hb
  have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 b hb
  have h3 := ((h1.add h2).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) + 0 < 1))
  filter_upwards [h3] with n hn
  simp only [Function.comp_apply, Real.rpow_natCast, Real.rpow_zero, neg_mul] at hn
  linarith

/-- The handshake lemma. -/
private theorem sum_degree_eq {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Sym2 (Fin n))} (h : G.edgeFinset = S) : ∑ v, (G.degree v : ℝ) = 2 * #S := by
  rw [← h]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- The pairs `{x, a}` for `a ∈ U`. -/
private def star {n : ℕ} (U : Finset (Fin n)) (x : Fin n) : Finset (Sym2 (Fin n)) :=
  U.image fun a => s(x, a)

/-- In the random graph, the neighborhoods of at most `k` vertices, forming the set `U`, cover many
vertices outside `U` with exponentially small probability. -/
private theorem bernoulliProb_star_le {n k : ℕ} {p δ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2) (U : Finset (Fin n)) (hU : #U ≤ k) :
    FiniteSample.bernoulliProb p (⊤ : SimpleGraph (Fin n)).edgeFinset
      (fun S => (1 - (1 - p) ^ k + δ) * n ≤ #{x ∈ Uᶜ | ¬ Disjoint (star U x) S}) ≤
        Real.exp (-(δ ^ 2 / 4 * n)) := by
  have hpk0 : 0 ≤ (1 - p) ^ k := pow_nonneg (by linarith) k
  have hpk1 : (1 - p) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hB : ∀ x ∈ Uᶜ, star U x ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := fun x hx e he => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 he
    have : x ≠ a := fun h => mem_compl.1 hx (h ▸ ha)
    simpa using this
  have hBd : ((Uᶜ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (star U) :=
    fun x hx y hy hxy => by
      refine disjoint_left.2 fun e h1 h2 => ?_
      obtain ⟨a, ha, rfl⟩ := mem_image.1 h1
      obtain ⟨b, hb, hab⟩ := mem_image.1 h2
      rcases Sym2.eq_iff.1 hab with h | h
      · exact hxy h.1.symm
      · exact mem_compl.1 (mem_coe.1 hy) (h.1 ▸ ha)
  refine (FiniteSample.bernoulliProb_le_card_filter_le (P := fun x S => ¬ Disjoint (star U x) S)
    (E := star U) (N := n) hp hp1 hB hBd (fun x _ S => ?_) (by linarith) (by linarith)
    (fun x hx => ?_) hδ hδ2 ?_).trans_eq (by ring_nf)
  · rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, inter_comm S, ← inter_assoc,
      inter_self]
  · rw [FiniteSample.bernoulliProb_not, FiniteSample.bernoulliProb_disjoint (hB x hx)]
    exact sub_le_sub_left (pow_le_pow_of_le_one (by linarith) (by linarith)
      (card_image_le.trans hU)) 1
  · exact_mod_cast (card_le_univ Uᶜ).trans_eq (Fintype.card_fin n)

/-- In the random graph many pairs are not chosen only with exponentially small probability. -/
private theorem bernoulliProb_card_sdiff_le {n : ℕ} (hn : 3 ≤ n) {p δ : ℝ} (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2) :
    FiniteSample.bernoulliProb p (⊤ : SimpleGraph (Fin n)).edgeFinset
      (fun S => (1 - p + δ) * (n * (n - 1) / 2) ≤
        #{e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset | e ∉ S}) ≤ Real.exp (-(δ ^ 2 / 4 * n)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine (FiniteSample.bernoulliProb_le_card_filter_le (P := fun e S => e ∉ S)
    (E := fun e => {e}) hp hp1 (fun e he => singleton_subset_iff.2 he)
    (fun a _ b _ hab => disjoint_singleton.2 hab) (fun e _ S => by simp) (by linarith)
    (by linarith) (fun e he => ?_) hδ hδ2 (le_of_eq ?_)).trans ?_
  · have h := FiniteSample.bernoulliProb_disjoint (singleton_subset_iff.2 he) p
    simp only [disjoint_singleton_left, card_singleton, pow_one] at h
    exact h.le
  · rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.cast_choose_two]
  · refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have : (n : ℝ) ≤ n * (n - 1) / 2 := by nlinarith
    linear_combination δ ^ 2 / 4 * this

open scoped Classical in
/-- A choice of edges of the complete graph with `n` vertices such that at least the fraction
`p - δ` of all pairs is chosen and all unions of `k` neighborhoods have at most
`(1 - (1 - p) ^ k + δ) n + k` vertices, provided the union bound applies. -/
private theorem exists_graph_of_lt_one {n k : ℕ} (hn : 3 ≤ n) {p δ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (h : ((n : ℝ) ^ k + 1) * Real.exp (-(δ ^ 2 / 4 * n)) < 1) :
    ∃ G : SimpleGraph (Fin n), (p - δ) * (n * (n - 1)) ≤ ∑ v, (G.degree v : ℝ) ∧
      ∀ u : Fin k → Fin n, (#(univ.biUnion fun i => G.neighborFinset (u i)) : ℝ) ≤
        (1 - (1 - p) ^ k + δ) * n + k := by
  set E₀ : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset with hE₀
  have hE₀c : (#E₀ : ℝ) = n * (n - 1) / 2 := by
    rw [hE₀, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
      Nat.cast_choose_two]
  have himage : ∀ u : Fin k → Fin n, #(univ.image u) ≤ k := fun u =>
    card_image_le.trans_eq (by simp)
  -- a sample that avoids all unwanted events
  obtain ⟨S, hS, hS'⟩ := FiniteSample.exists_forall_not_of_sum_bernoulliProb_lt_one (p := p)
    (V := E₀) (W := (univ : Finset (Option (Fin k → Fin n)))) (P := fun o S => o.elim
      ((1 - p + δ) * (n * (n - 1) / 2) ≤ #{e ∈ E₀ | e ∉ S})
      fun u => (1 - (1 - p) ^ k + δ) * n ≤
        #{x ∈ (univ.image u)ᶜ | ¬ Disjoint (star (univ.image u) x) S}) hp hp1 (by
      refine lt_of_le_of_lt ?_ h
      rw [Fintype.sum_option, add_comm, add_one_mul]
      refine add_le_add ((sum_le_sum fun u _ =>
        bernoulliProb_star_le hp hp1 hδ hδ2 (univ.image u) (himage u)).trans_eq (by simp))
        (bernoulliProb_card_sdiff_le hn hp hp1 hδ hδ2))
  obtain ⟨G, hGdef⟩ : ∃ G, G = SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n))) := ⟨_, rfl⟩
  refine ⟨G, ?_, fun u => ?_⟩
  · have h1 := not_le.1 (hS' none (mem_univ _))
    have h2 : (#{e ∈ E₀ | e ∉ S} : ℝ) + #S = #E₀ := by
      rw [filter_notMem_eq_sdiff]
      exact_mod_cast card_sdiff_add_card_eq_card hS
    have h3 : G.edgeFinset = S := by
      ext e
      simp only [hGdef, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
        mem_coe, and_iff_left_iff_imp]
      intro he
      simpa [hE₀] using hS he
    rw [sum_degree_eq h3]
    change (#{e ∈ E₀ | e ∉ S} : ℝ) < (1 - p + δ) * (n * (n - 1) / 2) at h1
    linear_combination 2 * h1 - 2 * h2 - 2 * hE₀c
  · have h1 := not_le.1 (hS' (some u) (mem_univ _))
    change (#{x ∈ (univ.image u)ᶜ | ¬ Disjoint (star (univ.image u) x) S} : ℝ) <
      (1 - (1 - p) ^ k + δ) * n at h1
    have h2 : (univ.biUnion fun i => G.neighborFinset (u i)) ⊆
        univ.image u ∪ {x ∈ (univ.image u)ᶜ | ¬ Disjoint (star (univ.image u) x) S} :=
      fun x hx => by
        obtain ⟨i, -, hi⟩ := mem_biUnion.1 hx
        rw [SimpleGraph.mem_neighborFinset, hGdef, SimpleGraph.fromEdgeSet_adj] at hi
        by_cases hxu : x ∈ univ.image u
        · exact mem_union_left _ hxu
        · refine mem_union_right _ (mem_filter.2 ⟨mem_compl.2 hxu, not_disjoint_iff.2
            ⟨s(x, u i), mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i)), ?_⟩⟩)
          rw [Sym2.eq_swap]
          exact mem_coe.1 hi.1
    have h3 : (#(univ.biUnion fun i => G.neighborFinset (u i)) : ℝ) ≤
        k + #{x ∈ (univ.image u)ᶜ | ¬ Disjoint (star (univ.image u) x) S} := by
      exact_mod_cast (card_le_card h2).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (himage u) _))
    linarith

open scoped Classical in
/-- **The random graph**: for `0 ≤ c < 1` and large `n` there is a graph with `n` vertices and
average degree at least `c n` in which all unions of `k` neighborhoods have at most
`(1 - (1 - c) ^ k + ε) n` vertices. This is the first example of the introduction of
arXiv:2604.27639. -/
theorem eventually_exists_random_cover_le {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), c * n ^ 2 ≤ ∑ v, (G.degree v : ℝ) ∧
      ∀ u : Fin k → Fin n, (#(univ.biUnion fun i => G.neighborFinset (u i)) : ℝ) ≤
        (1 - (1 - c) ^ k + ε) * n := by
  -- the edge probability is `c + 2 δ`
  obtain ⟨δ, hδ0, hδ1, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < (1 - c) / 2 ∧ δ < ε / 3 ∧
      1 - (1 - (c + 2 * δ)) ^ k < 1 - (1 - c) ^ k + ε / 3 := by
    have h1 : Tendsto (fun d : ℝ => 1 - (1 - (c + 2 * d)) ^ k) (𝓝 0) (𝓝 (1 - (1 - c) ^ k)) := by
      have : Continuous fun d : ℝ => 1 - (1 - (c + 2 * d)) ^ k := by fun_prop
      simpa using this.tendsto 0
    have h2 : ∀ᶠ d in 𝓝[>] (0 : ℝ), 1 - (1 - (c + 2 * d)) ^ k < 1 - (1 - c) ^ k + ε / 3 :=
      (h1.eventually (gt_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ {a : ℝ}, 0 < a → ∀ᶠ d in 𝓝[>] (0 : ℝ), d < a := fun {a} ha =>
      Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds ha : ∀ᶠ d in 𝓝 0, d < a)
    obtain ⟨d, h4, h5, h6, h7⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      ((h3 (by linarith : 0 < (1 - c) / 2)).and
        ((h3 (by linarith : 0 < ε / 3)).and h2))).exists
    exact ⟨d, h4, h5, h6, h7⟩
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop 3, hnat.eventually_ge_atTop (2 / δ),
    hnat.eventually_ge_atTop (k / (ε / 3)),
    eventually_pow_add_one_mul_exp_lt_one k (b := δ ^ 2 / 4) (by positivity)] with n h1 h2 h3 h4
  rw [div_le_iff₀ (by linarith)] at h2 h3
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨G, hG, hG'⟩ := exists_graph_of_lt_one (p := c + 2 * δ) h1 (by linarith) (by linarith)
    hδ0.le (by linarith) h4
  refine ⟨G, le_trans ?_ hG, fun u => (hG' u).trans ?_⟩
  · have h5 : 0 ≤ n * (δ * n - (c + δ)) := mul_nonneg hn0 (by linarith)
    linear_combination h5
  · have h5 := mul_le_mul_of_nonneg_right (add_le_add hδ3.le hδ2.le) hn0
    linear_combination h5 + h3

/-- Deleting edges makes the average degree as close to `c n` as the parity allows. -/
private theorem exists_le_and_sum_degree_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {c : ℝ} (h : c * n ^ 2 ≤ ∑ v, (G.degree v : ℝ)) (hc : 0 ≤ c) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj), H ≤ G ∧
      c * n ^ 2 ≤ ∑ v, (H.degree v : ℝ) ∧ ∑ v, (H.degree v : ℝ) ≤ c * n ^ 2 + 2 := by
  classical
  rw [sum_degree_eq rfl] at h
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (s := G.edgeFinset) (n := ⌈c * n ^ 2 / 2⌉₊)
    (Nat.ceil_le.2 (by linarith))
  have hTG : (T : Set (Sym2 (Fin n))) ⊆ G.edgeSet := fun e he =>
    SimpleGraph.mem_edgeFinset.1 (hT he)
  obtain ⟨H, hHdef⟩ : ∃ H, H = SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin n))) := ⟨_, rfl⟩
  have hH : H.edgeFinset = T := by
    ext e
    simp only [hHdef, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      mem_coe, and_iff_left_iff_imp]
    exact fun he => G.not_isDiag_of_mem_edgeSet (hTG he)
  have hH' : ∑ v, (H.degree v : ℝ) = 2 * ⌈c * n ^ 2 / 2⌉₊ := by
    rw [← hTc, sum_degree_eq hH]
  refine ⟨H, inferInstance, ?_, ?_, ?_⟩
  · exact hHdef ▸ (SimpleGraph.fromEdgeSet_mono hTG).trans_eq G.fromEdgeSet_edgeSet
  · rw [hH']
    linarith [Nat.le_ceil (c * n ^ 2 / 2)]
  · rw [hH']
    linarith [Nat.ceil_lt_add_one (a := c * n ^ 2 / 2) (by positivity)]

/-- **The bound for `k` neighborhoods is essentially tight**, stated in the abstract of
arXiv:2604.27639: let `0 ≤ c < 1` and `ε > 0`. For all large `n` there is a graph with `n` vertices,
whose average degree lies between `c n` and `c n + 2 / n`, such that any `k` neighborhoods together
cover at most `(min (1 - (1 - c) ^ k) (√c) + ε) * n` vertices. -/
theorem eventually_exists_card_biUnion_neighborFinset_le {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      c * n ≤ (∑ v, (G.degree v : ℝ)) / n ∧ (∑ v, (G.degree v : ℝ)) / n ≤ c * n + 2 / n ∧
      ∀ u : Fin k → Fin n, (#(univ.biUnion fun i => G.neighborFinset (u i)) : ℝ) ≤
        (min (1 - (1 - c) ^ k) (√c) + ε) * n := by
  classical
  have key : ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), c * n ^ 2 ≤ ∑ v, (G.degree v : ℝ) ∧
      ∀ u : Fin k → Fin n, (#(univ.biUnion fun i => G.neighborFinset (u i)) : ℝ) ≤
        (min (1 - (1 - c) ^ k) (√c) + ε) * n := by
    rcases le_total (1 - (1 - c) ^ k) (√c) with h | h
    · rw [min_eq_left h]
      exact eventually_exists_random_cover_le hc hc1 k hε
    · rw [min_eq_right h]
      exact eventually_exists_clique_cover_le hc hc1 k hε
  filter_upwards [key, eventually_gt_atTop 0] with n ⟨G, h1, h2⟩ hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨H, hdec, h3, h4, h5⟩ := exists_le_and_sum_degree_le G h1 hc
  refine ⟨H, hdec, ?_, ?_, fun u => le_trans ?_ (h2 u)⟩
  · rw [le_div_iff₀ hn0]
    linarith
  · rw [div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']
    linarith
  · refine Nat.cast_le.2 (card_le_card (biUnion_mono fun i _ x hx => ?_))
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    exact h3 hx

end TopComb.NeighborhoodCover
