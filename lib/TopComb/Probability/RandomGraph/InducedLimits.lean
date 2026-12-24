module

public import TopComb.Probability.RandomGraph.InducedCopies

/-!
# Induced copies for a varying edge probability

For a graph whose induced subgraphs have at most `k` times as many edges as vertices,
fix a distinguished set of `k + 1` vertices. If `n p^k → ∞` and `n p^(k + 1) → 0`, then
with high probability there is an induced copy in which the distinguished set has
no common neighbor outside the copy. We apply the finite second-moment estimate at
the exponent `-log p / log n`, which may vary with `n`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace TopComb.RandomGraph

open Filter SimpleGraph Finset unitInterval MeasureTheory

private theorem exists_pw {n k : ℕ} {p : I} (hn : 1 < n) (hk : 1 ≤ k)
    (hp : 1 ≤ (n : ℝ) * (p : ℝ) ^ k) :
    ∃ α : ℝ, 0 ≤ α ∧ α * k ≤ 1 ∧ pw α n = p ∧
      (n : ℝ) ^ (-(1 - α * k)) = ((n : ℝ) * (p : ℝ) ^ k)⁻¹ := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hp0 : 0 < (p : ℝ) := by
    refine lt_of_le_of_ne p.property.1 ?_
    intro h
    rw [← h, zero_pow (by omega : k ≠ 0), mul_zero] at hp
    exact one_pos.not_ge hp
  let α := -Real.log p / Real.log n
  have ha : 0 ≤ α := div_nonneg (neg_nonneg.mpr
    (Real.log_nonpos p.property.1 p.property.2)) (Real.log_pos hn').le
  have he : pw α n = p := by
    apply Subtype.ext
    rw [pw_coe ha hn.le, Real.rpow_def_of_pos hn0]
    have hlog := (Real.log_pos hn').ne'
    rw [show Real.log n * -α = Real.log p by unfold α; field_simp, Real.exp_log hp0]
  have hpow : (n : ℝ) ^ (1 - α * k) = (n : ℝ) * (p : ℝ) ^ k := by
    rw [← he, pw_pow ha hn.le, sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_one, mul_comm α]
  have hx : (n : ℝ) ^ (0 : ℝ) ≤ (n : ℝ) ^ (1 - α * k) := by
    rw [Real.rpow_zero, hpow]
    exact hp
  refine ⟨α, ha, sub_nonneg.mp ((Real.rpow_le_rpow_left_iff hn').mp hx), he, ?_⟩
  rw [Real.rpow_neg hn0.le, hpow]

/-- Induced copies avoiding a common neighbor of a prescribed set, for arbitrary
sequences of edge probabilities in the two-limit regime of Kahle's theorem. -/
theorem whp_exists_induced_free_of_limits {m k : ℕ} (H : SimpleGraph (Fin m))
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hbal : ∀ U, 1 * eIn H U ≤ k * #U)
    (X : Finset (Fin m)) (hX : #X = k + 1) {p : ℕ → I}
    (hlo : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) ^ k) atTop atTop)
    (hhi : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) ^ (k + 1)) atTop (nhds 0)) :
    WHP p fun n G => ∃ e : Fin m ↪o Fin n, Induced H G e.toEmbedding ∧
      ∀ u, u ∉ Set.range e → ¬ ∀ i ∈ X, G.Adj u (e i) := by
  let c : ℝ := 1 / (2 ^ m * m.factorial)
  let K : ℝ := (m + 1) * 2 ^ m
  let L := #(pairsIn (univ : Finset (Fin m)) \ H.edgeFinset)
  have hp : Tendsto (fun n : ℕ => (p n : ℝ)) atTop (nhds 0) := by
    refine (hhi.div_atTop hlo).congr' ?_
    filter_upwards [hlo.eventually (eventually_gt_atTop 0)] with n hn
    rw [pow_succ, ← mul_assoc, mul_div_cancel_left₀ _ hn.ne']
  have hq : Tendsto (fun n : ℕ => (1 - (p n : ℝ)) ^ L) atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).pow L
  have hlim : Tendsto (fun n : ℕ => 8 / c * ((n : ℝ) * (p n : ℝ) ^ k)⁻¹ +
      16 * K / c * ((n : ℝ) * (p n : ℝ) ^ k)⁻¹ +
      2 * ((n : ℝ) * (p n : ℝ) ^ (k + 1) + (n : ℝ) * (p n : ℝ) ^ (k + 1))) atTop
      (nhds 0) := by
    simpa using (((hlo.inv_tendsto_atTop.const_mul (8 / c)).add
      (hlo.inv_tendsto_atTop.const_mul (16 * K / c))).add ((hhi.add hhi).const_mul 2))
  rw [whp_iff_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (2 * m), hlo.eventually (eventually_ge_atTop 1),
    hq.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hpn hnq
  have hn1 : 1 < n := by omega
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn1.le
  obtain ⟨α, ha, hak, he, hi⟩ := exists_pw hn1 hk hpn
  have hE : (#H.edgeFinset : ℝ) ≤ (k : ℝ) * m := by
    have h := hbal univ
    rw [one_mul, eIn_univ, card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (n : ℝ) ^ (-((m : ℝ) - α * #H.edgeFinset)) ≤
      ((n : ℝ) * (p n : ℝ) ^ k)⁻¹ := by
    rw [← hi]
    apply Real.rpow_le_rpow_of_exponent_le hn'
    linarith [mul_le_mul_of_nonneg_left hE ha,
      mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hak)]
  have h2 : (n : ℝ) ^ (-(2 * (1 - α * k))) ≤ ((n : ℝ) * (p n : ℝ) ^ k)⁻¹ := by
    rw [← hi]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  have h := real_no_induced_free_le H (by decide : 0 < 1) hbal ha
    (by simpa using hak) X X hn hn1.le (by rw [he]; exact hnq)
  simp only [he, hX, and_self, Nat.cast_one, div_one] at h
  refine h.trans ?_
  unfold c K
  gcongr

end TopComb.RandomGraph
