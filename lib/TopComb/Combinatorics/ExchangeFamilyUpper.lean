module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TopComb.Combinatorics.ExchangeFamilyConstruction

/-!
# Upper bounds for the size of families of finite sets with an exchange property

The constructions of `TopComb.Combinatorics.ExchangeFamilyConstruction` with suitable numbers of
parts give, for every `ε > 0` and all sufficiently large `n`:

* `TopComb.eventually_exists_swapExchange_card_le`: an atomic downward closed family of at most
  `2 ^ ((1 + ε) √(2 n log₂ n))` subsets of a set with `n` elements with the exchange property of
  K. Adiprasito, S. Avvakumov and R. Karasev.
* `TopComb.eventually_exists_strongExchange_card_le`: an atomic downward closed family with the
  stronger exchange property whose members have at most `(1 + ε) n / log₂ n` elements. It has at
  most `2 ^ ((1 + ε) n log₂ log₂ n / log₂ n)` members.

These are the bound (3) and Theorem 3 of P. Frankl, J. Pach and D. Pálvölgyi (arXiv:2103.14358).
-/

@[expose] public section

open Finset Filter Real

namespace TopComb

/-- A family of sets with at most `ρ` elements in a set with `n` elements, `0 < ρ ≤ n`, has at most
`(e n / ρ) ^ ρ` members. -/
theorem card_le_rpow_of_card_le {α : Type*} [Fintype α] {𝓕 : Finset (Finset α)} {ρ : ℝ}
    (h0 : 0 < ρ) (hρ : ρ ≤ Fintype.card α) (h : ∀ F ∈ 𝓕, (#F : ℝ) ≤ ρ) :
    (#𝓕 : ℝ) ≤ (exp 1 * Fintype.card α / ρ) ^ ρ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Fintype.card α := ⟨_, rfl⟩
  rw [← hn] at hρ ⊢
  have hn0 : (0 : ℝ) < n := h0.trans_le hρ
  have hq : 1 ≤ n / ρ := (one_le_div h0).mpr hρ
  have hq0 : 0 < n / ρ := by positivity
  calc (#𝓕 : ℝ) = ∑ _F ∈ 𝓕, (1 : ℝ) := by simp
    _ ≤ ∑ F ∈ 𝓕, (n / ρ) ^ ρ * (ρ / n) ^ #F := sum_le_sum fun F hF => by
        have h1 : (ρ / n) ^ #F = (n / ρ) ^ (-(#F : ℝ)) := by
          rw [rpow_neg hq0.le, rpow_natCast, ← inv_pow, inv_div]
        rw [h1, ← rpow_add hq0]
        exact one_le_rpow hq (by linarith [h F hF])
    _ ≤ ∑ F : Finset α, (n / ρ) ^ ρ * (ρ / n) ^ #F :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = (n / ρ) ^ ρ * (ρ / n + 1) ^ n := by
        rw [← mul_sum, hn, ← Fintype.sum_pow_mul_eq_add_pow]
        simp
    _ ≤ (n / ρ) ^ ρ * exp ρ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (ρ / n + 1) ^ n ≤ exp (ρ / n) ^ n :=
              pow_le_pow_left₀ (by positivity) (add_one_le_exp _) n
          _ = exp ρ := by rw [← exp_nat_mul, mul_div_cancel₀ _ hn0.ne']
    _ = _ := by
        rw [mul_div_assoc, mul_rpow (exp_pos 1).le hq0.le, ← exp_mul, one_mul, mul_comm]

/-- The binary logarithm is eventually smaller than every multiple of a power. -/
theorem eventually_logb_le_mul_rpow {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, logb 2 n ≤ c * (n : ℝ) ^ r := by
  have hl : 0 < log 2 := log_pos one_lt_two
  have h := (isLittleO_log_rpow_atTop hr).bound (show 0 < c * log 2 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [norm_of_nonneg (log_nonneg hn1'), norm_of_nonneg (by positivity)] at hn
  rw [logb, div_le_iff₀ hl]
  linarith

theorem tendsto_logb_natCast_atTop : Tendsto (fun n : ℕ => logb 2 n) atTop atTop :=
  (tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop

/-- **Small families with the exchange property of Adiprasito, Avvakumov and Karasev**, the bound
(3) of P. Frankl, J. Pach and D. Pálvölgyi, *Exchange properties of finite set-systems* (2021),
arXiv:2103.14358: for every `ε > 0` and all sufficiently large `n` there is an atomic downward
closed family of at most `2 ^ ((1 + ε) √(2 n log₂ n))` subsets of `{0, …, n - 1}` with this exchange
property. -/
theorem eventually_exists_swapExchange_card_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ 𝓕 : Finset (Finset (Fin n)), IsAtomicFamily 𝓕 ∧
      IsLowerSet (𝓕 : Set (Finset (Fin n))) ∧ HasSwapExchange 𝓕 ∧
      (#𝓕 : ℝ) ≤ 2 ^ ((1 + ε) * √(2 * n * logb 2 n)) := by
  obtain ⟨η, hη0, hη1, hη⟩ : ∃ η > 0, η ≤ 1 / 2 ∧ 2 * η ≤ ε :=
    ⟨min (1 / 2) (ε / 2), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 2) (ε / 2)]⟩
  filter_upwards [eventually_logb_le_mul_rpow (c := 1 / 2) (r := 2 * η) (by norm_num)
      (by positivity), eventually_logb_le_mul_rpow (c := η / 2) (r := 1 / 2) (by positivity)
      (by norm_num), tendsto_logb_natCast_atTop.eventually_ge_atTop 2, eventually_ge_atTop 16]
    with n hn1 hn2 hL hn16
  have hn : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  obtain ⟨L, hLdef⟩ : ∃ L, L = logb 2 n := ⟨_, rfl⟩
  rw [← hLdef] at hn1 hn2 hL ⊢
  obtain ⟨W, hW⟩ : ∃ W, W = √(2 * n * L) := ⟨_, rfl⟩
  rw [← hW]
  have hW2 : W ^ 2 = 2 * n * L := by rw [hW]; exact sq_sqrt (by positivity)
  have hW8 : 8 ≤ W := by
    rw [hW]
    refine le_sqrt_of_sq_le ?_
    nlinarith
  have hWn : √n ≤ W := by
    rw [hW]
    refine sqrt_le_sqrt ?_
    nlinarith
  have hL0 : 0 < L := by linarith
  -- The parts have `s` elements, and there are `t` parts.
  have hs1 := Nat.le_ceil (W / 2)
  have hs2 := Nat.ceil_lt_add_one (show 0 ≤ W / 2 by positivity)
  have ht1 := Nat.le_ceil (W / L)
  have ht2 := Nat.ceil_lt_add_one (show 0 ≤ W / L by positivity)
  have hts : n ≤ ⌈W / L⌉₊ * ⌈W / 2⌉₊ := by
    have h1 : (n : ℝ) ≤ ⌈W / L⌉₊ * ⌈W / 2⌉₊ := by
      calc (n : ℝ) = W / L * (W / 2) := by
            rw [div_mul_div_comm, ← sq, hW2]
            field_simp
        _ ≤ _ := mul_le_mul ht1 hs1 (by positivity) (by positivity)
    exact_mod_cast h1
  have ht0 : 1 ≤ ⌈W / L⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨𝓕, h1, h2, h3, h4⟩ := exists_swapExchange_card_le ht0 hts
  refine ⟨𝓕, h1, h2, h3, ?_⟩
  -- The numbers `s + 1` and `t` are at most `n ^ (1/2 + η)`.
  have hWpow : W ≤ (n : ℝ) ^ (1 / 2 + η) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hW2, ← rpow_natCast, ← rpow_mul (by positivity)]
    calc 2 * n * L ≤ 2 * n * (1 / 2 * (n : ℝ) ^ (2 * η)) :=
          mul_le_mul_of_nonneg_left hn1 (by positivity)
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 * η) := by rw [rpow_one]; ring
      _ = _ := by
          rw [← rpow_add (by linarith)]
          congr 1
          push_cast
          ring
  have hWL : W / L ≤ W / 2 := div_le_div_of_nonneg_left (by linarith) two_pos hL
  have hbase : (n : ℝ) ^ (1 / 2 + η) = 2 ^ ((1 / 2 + η) * L) := by
    have : (2 : ℝ) ^ L = n := by
      rw [hLdef]
      exact rpow_logb two_pos (by norm_num) (by linarith)
    rw [mul_comm, rpow_mul two_pos.le, this]
  have hcard : (#𝓕 : ℝ) ≤ 2 ^ (⌈W / 2⌉₊ : ℝ) * 2 ^ ((1 / 2 + η) * L * ⌈W / L⌉₊) := by
    have h5 : (#𝓕 : ℝ) ≤ ⌈W / L⌉₊ * (2 ^ ⌈W / 2⌉₊ * ((⌈W / 2⌉₊ : ℝ) + 1) ^ (⌈W / L⌉₊ - 1)) := by
      exact_mod_cast h4
    refine h5.trans ?_
    rw [rpow_mul two_pos.le _ (⌈W / L⌉₊ : ℝ), ← hbase, rpow_natCast, rpow_natCast]
    calc ⌈W / L⌉₊ * (2 ^ ⌈W / 2⌉₊ * ((⌈W / 2⌉₊ : ℝ) + 1) ^ (⌈W / L⌉₊ - 1))
        ≤ (n : ℝ) ^ (1 / 2 + η) *
            (2 ^ ⌈W / 2⌉₊ * ((n : ℝ) ^ (1 / 2 + η)) ^ (⌈W / L⌉₊ - 1)) := by
          refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)) (by positivity)
            (by positivity)
      _ = 2 ^ ⌈W / 2⌉₊ * ((n : ℝ) ^ (1 / 2 + η)) ^ (⌈W / L⌉₊ - 1 + 1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel ht0]
  refine hcard.trans ?_
  rw [← rpow_add two_pos]
  refine rpow_le_rpow_of_exponent_le one_le_two ?_
  have h6 : (1 / 2 + η) * L * ⌈W / L⌉₊ ≤ (1 / 2 + η) * L * (W / L + 1) :=
    mul_le_mul_of_nonneg_left ht2.le (by positivity)
  have h7 : (1 / 2 + η) * L * (W / L + 1) = (1 / 2 + η) * W + (1 / 2 + η) * L := by
    field_simp
  have h8 : L ≤ η / 2 * W := by
    rw [← sqrt_eq_rpow] at hn2
    exact hn2.trans (mul_le_mul_of_nonneg_left hWn (by positivity))
  have h9 : (1 / 2 + η) * L ≤ L := mul_le_of_le_one_left hL0.le (by linarith)
  have h10 : 2 * η * W ≤ ε * W := mul_le_mul_of_nonneg_right hη (by linarith)
  linarith

/-- **Families with the stronger exchange property and small members**, Theorem 3 of P. Frankl,
J. Pach and D. Pálvölgyi, *Exchange properties of finite set-systems* (2021), arXiv:2103.14358,
where the constants `2 + o(1)` are printed: for every `ε > 0` and all sufficiently large `n` there
is an atomic downward closed family `𝓕` of subsets of `{0, …, n - 1}` such that for any two disjoint
members `A`, `B` with `|A| ≤ |B|`, `B ≠ ∅`, there is `b ∈ B` with `A ∪ {b} ∈ 𝓕`. The members have
at most `(1 + ε) n / log₂ n` elements, and there are at most `2 ^ ((1 + ε) n log₂ log₂ n / log₂ n)`
members. -/
theorem eventually_exists_strongExchange_card_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ 𝓕 : Finset (Finset (Fin n)), IsAtomicFamily 𝓕 ∧
      IsLowerSet (𝓕 : Set (Finset (Fin n))) ∧
      (∀ A ∈ 𝓕, ∀ B ∈ 𝓕, B.Nonempty → Disjoint A B → #A ≤ #B → ∃ b ∈ B, insert b A ∈ 𝓕) ∧
      (∀ F ∈ 𝓕, (#F : ℝ) ≤ (1 + ε) * (n / logb 2 n)) ∧
      (#𝓕 : ℝ) ≤ 2 ^ ((1 + ε) * (n * logb 2 (logb 2 n) / logb 2 n)) := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ > 0, δ ≤ 1 / 5 ∧ 8 * δ ≤ ε :=
    ⟨min (1 / 5) (ε / 8), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 5) (ε / 8)]⟩
  have hLL : Tendsto (fun n : ℕ => logb 2 (logb 2 n)) atTop atTop :=
    (tendsto_logb_atTop one_lt_two).comp tendsto_logb_natCast_atTop
  filter_upwards [eventually_logb_le_mul_rpow (c := δ / 2) (r := δ) (by positivity) hδ0,
    tendsto_logb_natCast_atTop.eventually_ge_atTop (4 / δ), hLL.eventually_ge_atTop (2 / δ),
    eventually_ge_atTop 1] with n hn1 hn2 hn3 hn4
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn4
  obtain ⟨L, hLdef⟩ : ∃ L, L = logb 2 n := ⟨_, rfl⟩
  rw [← hLdef] at hn1 hn2 hn3 ⊢
  have hδL : 4 ≤ L * δ := (div_le_iff₀ hδ0).mp hn2
  have hL20 : 20 ≤ L := by nlinarith
  have hL0 : 0 < L := by linarith
  have hpow : (2 : ℝ) ^ L = n := by
    rw [hLdef]
    exact rpow_logb two_pos (by norm_num) (by linarith)
  -- The parts have `k` elements, and there are `t` parts.
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊(1 - δ) * L⌋₊ := ⟨_, rfl⟩
  have hδL0 : 0 ≤ (1 - δ) * L := mul_nonneg (by linarith) hL0.le
  have hk1 : (k : ℝ) ≤ (1 - δ) * L := hk ▸ Nat.floor_le hδL0
  have hk2 : (1 - 2 * δ) * L ≤ k := by
    have := Nat.lt_floor_add_one ((1 - δ) * L)
    rw [← hk] at this
    linarith
  have hk3 : 2 ≤ k := by
    have : (2 : ℝ) ≤ k := by nlinarith
    exact_mod_cast this
  have hk0 : (0 : ℝ) < k := by positivity
  have ht1 := Nat.le_ceil ((n : ℝ) / k)
  have ht2 := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) / k by positivity)
  have hts : n ≤ ⌈(n : ℝ) / k⌉₊ * k := by
    have h1 : (n : ℝ) ≤ ⌈(n : ℝ) / k⌉₊ * k := (div_le_iff₀ hk0).mp ht1
    exact_mod_cast h1
  obtain ⟨𝓕, h1, h2, h3, h4⟩ := exists_strongExchange_card_le hk3 hts
  have hnL : 0 < n / L := by positivity
  -- The size of the members.
  have hrank : ∀ F ∈ 𝓕, (#F : ℝ) ≤ (1 + 5 * δ) * (n / L) := by
    intro F hF
    have h5 : (#F : ℝ) ≤ ⌈(n : ℝ) / k⌉₊ + 2 ^ (k - 2) := by exact_mod_cast h4 F hF
    have h6 : (n : ℝ) / k ≤ (1 + 4 * δ) * (n / L) := by
      rw [div_le_iff₀ hk0]
      have h7 : 1 ≤ (1 + 4 * δ) * (1 - 2 * δ) := by nlinarith
      calc (n : ℝ) = 1 * n := (one_mul _).symm
        _ ≤ (1 + 4 * δ) * (1 - 2 * δ) * n := mul_le_mul_of_nonneg_right h7 (by linarith)
        _ = (1 + 4 * δ) * (n / L) * ((1 - 2 * δ) * L) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hk2 (by positivity)
    have h7 : (1 : ℝ) + 2 ^ (k - 2) ≤ δ * (n / L) := by
      have h8 : (2 : ℝ) ^ (k - 2) ≤ (n : ℝ) ^ (1 - δ) := by
        rw [← hpow, ← rpow_mul two_pos.le, ← rpow_natCast]
        refine rpow_le_rpow_of_exponent_le one_le_two ?_
        rw [mul_comm]
        refine le_trans ?_ hk1
        exact_mod_cast Nat.sub_le k 2
      have h9 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - δ) := one_le_rpow hn (by linarith)
      have h10 : (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ δ = n := by
        rw [← rpow_add (by linarith), sub_add_cancel, rpow_one]
      have h11 : 2 * (n : ℝ) ^ (1 - δ) ≤ δ * (n / L) := by
        rw [mul_div_assoc', le_div_iff₀ hL0]
        calc 2 * (n : ℝ) ^ (1 - δ) * L ≤ 2 * (n : ℝ) ^ (1 - δ) * (δ / 2 * (n : ℝ) ^ δ) :=
              mul_le_mul_of_nonneg_left hn1 (by positivity)
          _ = δ * ((n : ℝ) ^ (1 - δ) * (n : ℝ) ^ δ) := by ring
          _ = δ * n := by rw [h10]
      linarith
    linarith
  refine ⟨𝓕, h1, h2, h3, fun F hF => (hrank F hF).trans
    (mul_le_mul_of_nonneg_right (by linarith) hnL.le), ?_⟩
  -- The number of the members.
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 + 5 * δ) * (n / L) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρn : ρ ≤ n := by
    rw [hρ, mul_div_assoc', div_le_iff₀ hL0, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 := card_le_rpow_of_card_le hρ0 (by rwa [Fintype.card_fin]) (hρ ▸ hrank)
  rw [Fintype.card_fin] at h5
  refine h5.trans ?_
  have h6 : exp 1 * n / ρ ≤ 4 * L := by
    rw [div_le_iff₀ hρ0, hρ]
    have h7 : exp 1 ≤ 4 := by linarith [exp_one_lt_d9]
    calc exp 1 * n ≤ 4 * n := mul_le_mul_of_nonneg_right h7 (by linarith)
      _ = 4 * L * (1 * (n / L)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith) hnL.le) (by linarith)
  obtain ⟨l, hl⟩ : ∃ l, l = logb 2 L := ⟨_, rfl⟩
  rw [← hl] at hn3 ⊢
  have h7 : 4 * L = 2 ^ (2 + l) := by
    rw [rpow_add two_pos, hl, rpow_logb two_pos (by norm_num) hL0]
    norm_num
  have hδl : 2 ≤ l * δ := (div_le_iff₀ hδ0).mp hn3
  have hl0 : 0 < l := by
    by_contra hcon
    nlinarith [not_lt.mp hcon]
  calc (exp 1 * n / ρ) ^ ρ ≤ (2 ^ (2 + l)) ^ ρ :=
        rpow_le_rpow (by positivity) (h7 ▸ h6) hρ0.le
    _ = 2 ^ ((2 + l) * ρ) := (rpow_mul two_pos.le _ _).symm
    _ ≤ _ := by
        refine rpow_le_rpow_of_exponent_le one_le_two ?_
        have h8 : (2 + l) * ρ ≤ (1 + δ) * l * ρ :=
          mul_le_mul_of_nonneg_right (by linarith) hρ0.le
        refine h8.trans ?_
        rw [hρ]
        have h9 : (1 + δ) * (1 + 5 * δ) ≤ 1 + ε := by nlinarith
        calc (1 + δ) * l * ((1 + 5 * δ) * (n / L)) = (1 + δ) * (1 + 5 * δ) * (n * l / L) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h9 (by positivity)

end TopComb
