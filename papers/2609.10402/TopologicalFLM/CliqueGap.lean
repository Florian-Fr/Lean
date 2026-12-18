module

public import TopologicalFLM.CliqueApproximation

/-!
# Integer thresholds for the clique gap and the box complex

For large graph order, the logarithmic factor in Corollary 32 fits between the two polynomial
gap factors. The threshold for both the index and coindex is one less than the clique threshold.
-/

@[expose] public section

noncomputable section

open Filter TopComb TopComb.BoxComplex

namespace TopologicalFLM.Box

/-- For every positive exponent the logarithmic loss is eventually strictly smaller than the
power of the graph order, even after a factor of two for the threshold shift. -/
theorem eventually_eight_log_sq_lt_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → 8 * Real.log (2 * n) ^ 2 < (n : ℝ) ^ δ := by
  obtain ⟨N₁, h₁⟩ := eventually_log_sq_le hδ
  have hp : 0 < δ / 2 := by positivity
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hp).eventually_ge_atTop (2 : ℝ))
  refine ⟨max 2 (max N₁ ⌈a⌉₊), le_max_left _ _, fun n hn => ?_⟩
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog := h₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hceil : ⌈a⌉₊ ≤ n := (le_max_right N₁ _).trans ((le_max_right 2 _).trans hn)
  have hpow : (2 : ℝ) ≤ (n : ℝ) ^ (δ / 2) :=
    ha n ((Nat.le_ceil a).trans (by exact_mod_cast hceil))
  calc
    8 * Real.log (2 * n) ^ 2 < 2 * (n : ℝ) ^ (δ / 2) := by linarith
    _ ≤ (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) := by
      exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hnpos.le _)
    _ = (n : ℝ) ^ δ := by rw [← Real.rpow_add hnpos]; congr 1; ring

/-- A clique of size at least `k` yields the box-complex coindex threshold `k - 1`. -/
theorem coindexGE_of_clique_threshold {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {k : ℕ} (hk : k ≤ G.cliqueNum) : CoindexGE (involution G) (k - 1) :=
  CoindexGE.of_le (cliqueNum_coindex G) (Nat.sub_le_sub_right hk 1)

/-- For any smaller exponent `γ < β` and sufficiently many vertices, the no case of a clique
gap with factor `n^β` gives a strict upper bound on the box-complex index below
`(k - 1) / n^γ`. Thus the same cutoff also bounds every admissible coindex dimension. -/
theorem index_lt_of_clique_gap {β γ : ℝ} (hγβ : γ < β) :
    ∃ N : ℕ, 2 ≤ N ∧
      ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (k : ℕ),
        N ≤ Fintype.card V → 2 ≤ k →
        (G.cliqueNum : ℝ) ≤ (k : ℝ) / (Fintype.card V : ℝ) ^ β →
        index (involution G) < (((k - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ γ : ℝ) := by
  obtain ⟨N, hN, hlog⟩ := eventually_eight_log_sq_lt_rpow (sub_pos.mpr hγβ)
  refine ⟨N, hN, fun {V} _ _ G k hn hk hclique => ?_⟩
  let n : ℝ := Fintype.card V
  let L : ℝ := Real.log (2 * n) ^ 2
  let b : ℝ := (k - 1 : ℕ)
  have hnpos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 0 < b := Nat.cast_pos.mpr (by omega)
  have hk' : (k : ℝ) ≤ 2 * b := by
    dsimp only [b]
    exact_mod_cast (show k ≤ 2 * (k - 1) by omega)
  have hL : 0 ≤ L := sq_nonneg _
  have hnp : 0 < n ^ β := Real.rpow_pos_of_pos hnpos _
  have hsplit : n ^ (β - γ) * n ^ γ = n ^ β := by
    rw [← Real.rpow_add hnpos]; congr 1; ring
  apply (index_bound G).trans_lt
  rw [WithTop.coe_lt_coe]
  change 4 * (G.cliqueNum : ℝ) * L < b / n ^ γ
  calc
    4 * (G.cliqueNum : ℝ) * L ≤ 4 * ((k : ℝ) / n ^ β) * L := by gcongr
    _ ≤ b * (8 * L) / n ^ β := by
      rw [show 4 * ((k : ℝ) / n ^ β) * L = (k : ℝ) * (4 * L) / n ^ β by ring]
      apply div_le_div_of_nonneg_right _ hnp.le
      calc (k : ℝ) * (4 * L) ≤ (2 * b) * (4 * L) :=
             mul_le_mul_of_nonneg_right hk' (by positivity)
        _ = b * (8 * L) := by ring
    _ < b * n ^ (β - γ) / n ^ β :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (hlog _ hn) hb) hnp
    _ = b / n ^ γ := by
      rw [← hsplit, mul_comm (n ^ (β - γ)) (n ^ γ),
        mul_div_mul_right _ _ (Real.rpow_pos_of_pos hnpos _).ne']

end TopologicalFLM.Box
