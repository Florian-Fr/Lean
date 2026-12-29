module

public import SymRestr.TheoremDAsymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The coefficient of Theorem D for cubic forms and for one form

* `SymRestr.realCountCoeff_cubic`: for `m` cubic forms
  `N_ℝ(3, …, 3) = 9^m ([t^m] + [t^{m-1}]) (4t² + 17t + 4)^m`;
* `SymRestr.realCountCoeff_cubic_one`, `SymRestr.realCountCoeff_cubic_two`,
  `SymRestr.realCountCoeff_cubic_three`: the values `189`, `37017` and `7439445` for `m = 1, 2, 3`;
* `SymRestr.realCountCoeff_cubic_asymptotic`: `N_ℝ(3, …, 3) ~ 5 / (2 √(πm)) · 225^m`;
* `SymRestr.log_realCountCoeff_cubic`: `log N_ℝ(3, …, 3) ~ m log 225`;
* `SymRestr.varV_bounds`: `v_d ≍ d³`;
* `SymRestr.log_realCountCoeff_one_form`: `log N_ℝ(d) ~ d³ log d / 12` for one form of odd degree.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology Real

namespace SymRestr

/-! ### Cubic forms -/

theorem factorC_three : factorC 3 = 9 := by decide +kernel

theorem oddPairs_three : oddPairs 3 = {(1, 2), (2, 1)} := by decide +kernel

/-- `g_3(t) = 4t² + 17t + 4`. -/
theorem polyG_three : polyG 3 =
    4 * Polynomial.X ^ 2 + 17 * Polynomial.X + 4 := by
  rw [polyG, oddPairs_three, prod_pair (by decide)]
  simp only [pairMult, Nat.reduceSub, Nat.reduceDiv, Nat.reduceAdd, pow_one, Nat.reducePow,
    Polynomial.C_1, one_mul]
  have h : (Polynomial.C 4 : Polynomial ℕ) = 4 := rfl
  rw [h]
  ring

/-- For `m` cubic forms `N_ℝ(3, …, 3) = 9^m ([t^m] + [t^{m-1}]) (4t² + 17t + 4)^m`. For `m = 0` the
second coefficient is zero. -/
theorem realCountCoeff_cubic (m : ℕ) : realCountCoeff (fun _ : Fin m => 3) =
    9 ^ m * ((((4 * Polynomial.X ^ 2 + 17 * Polynomial.X + 4) ^ m : Polynomial ℕ).coeff m : ℚ) +
      if m = 0 then 0 else
        (((4 * Polynomial.X ^ 2 + 17 * Polynomial.X + 4) ^ m : Polynomial ℕ).coeff (m - 1) : ℚ)) :=
    by
  have hd : ∀ _ : Fin m, Odd 3 := fun _ => by decide
  have hdeg : (∏ _ : Fin m, polyG 3).natDegree = 2 * m := by
    rw [natDegree_prod_polyG]
    have : degG 3 = 2 := by decide +kernel
    simp [this, mul_comm]
  rw [(theorem_D_formula hd rfl rfl).2, hdeg]
  simp only [prod_const, card_univ, Fintype.card_fin, polyG_three, factorC_three]
  rw [Nat.mul_div_cancel_left _ two_pos]
  simp

/-- The value `189` for one cubic form. -/
theorem realCountCoeff_cubic_one : realCountCoeff (fun _ : Fin 1 => 3) = 189 := by
  rw [realCountCoeff_cubic]
  simp [Polynomial.coeff_X, Polynomial.coeff_ofNat_mul]
  norm_num

/-- The value `37017` for two cubic forms. -/
theorem realCountCoeff_cubic_two : realCountCoeff (fun _ : Fin 2 => 3) = 37017 := by
  rw [realCountCoeff_cubic]
  have h : ((4 * Polynomial.X ^ 2 + 17 * Polynomial.X + 4) ^ 2 : Polynomial ℕ) =
      16 * Polynomial.X ^ 4 + 136 * Polynomial.X ^ 3 + 321 * Polynomial.X ^ 2 +
        136 * Polynomial.X + 16 := by ring
  rw [h]
  simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]
  norm_num

/-- The value `7439445` for three cubic forms. -/
theorem realCountCoeff_cubic_three : realCountCoeff (fun _ : Fin 3 => 3) = 7439445 := by
  rw [realCountCoeff_cubic]
  have h : ((4 * Polynomial.X ^ 2 + 17 * Polynomial.X + 4) ^ 3 : Polynomial ℕ) =
      64 * Polynomial.X ^ 6 + 816 * Polynomial.X ^ 5 + 3660 * Polynomial.X ^ 4 +
        6545 * Polynomial.X ^ 3 + 3660 * Polynomial.X ^ 2 + 816 * Polynomial.X + 64 := by ring
  rw [h]
  simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]
  norm_num

/-- `v_3 = 8/25`. -/
theorem varV_three : varV 3 = 8 / 25 := by
  rw [varV, oddPairs_three, sum_pair (by decide)]
  norm_num [pairMult]

theorem varSum_cubic (m : ℕ) : varSum (fun _ : Fin m => 3) = 8 / 25 * m := by
  simp [varSum, varV_three, mul_comm]

/-- **Cubic forms.** `N_ℝ(3, …, 3) ~ 5 / (2 √(πm)) · 225^m` for `m` cubic forms, `m → ∞`. -/
theorem realCountCoeff_cubic_asymptotic :
    Tendsto (fun m : ℕ => (realCountCoeff (fun _ : Fin m => 3) : ℝ) /
      (5 / (2 * √(π * m)) * 225 ^ m)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun m : ℕ => (⟨m, fun _ => 3⟩ : Σ m : ℕ, Fin m → ℕ)) atTop sigmaToInfty := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 (.of_forall fun m _ => ?_)⟩
    · refine Tendsto.congr (fun m => (varSum_cubic m).symm) ?_
      exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    · exact (by decide : Odd 3)
  refine (theorem_D_tendsto.comp h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (factorC 3 * (polyG 3).eval 1 : ℕ) = 225 := by
    rw [factorC_three, polyG_three]
    simp
  have h3 : √(2 / (π * (8 / 25 * m))) = 5 / (2 * √(π * m)) := by
    rw [show 2 / (π * (8 / 25 * m)) = (5 / 2) ^ 2 / (π * m) by field_simp; norm_num,
      sqrt_div (by positivity), sqrt_sq (by norm_num)]
    field_simp
  simp only [Function.comp_apply, realCountMain, h2, varSum_cubic, h3, prod_const, card_univ,
    Fintype.card_fin]
  norm_num

/-- If `f ~ g` and `log g ~ h → ∞`, then `log f ~ h`. -/
theorem tendsto_log_div_of_quotient {α : Type*} {L : Filter α} {f g h : α → ℝ}
    (hfg : Tendsto (fun a => f a / g a) L (𝓝 1)) (hg : ∀ᶠ a in L, 0 < g a) (hh : Tendsto h L atTop)
    (hgh : Tendsto (fun a => log (g a) / h a) L (𝓝 1)) :
    Tendsto (fun a => log (f a) / h a) L (𝓝 1) := by
  have h1 : Tendsto (fun a => log (f a / g a)) L (𝓝 0) := by
    simpa using hfg.log one_ne_zero
  have h2 := (h1.div_atTop hh).add hgh
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [hg, hfg.eventually_const_lt one_pos] with a ha hb
  have hf : f a ≠ 0 := fun h => by simp [h] at hb
  rw [log_div hf ha.ne']
  ring

/-- For `m` cubic forms `log N_ℝ(3, …, 3) ~ m log 225`. -/
theorem log_realCountCoeff_cubic :
    Tendsto (fun m : ℕ => log (realCountCoeff (fun _ : Fin m => 3) : ℝ) / (m * log 225)) atTop
      (𝓝 1) := by
  have h225 : 0 < log 225 := log_pos (by norm_num)
  have hcast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_log_div_of_quotient realCountCoeff_cubic_asymptotic ?_
    (hcast.atTop_mul_const h225) ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  · have h1 : Tendsto (fun m : ℕ => log m / m) atTop (𝓝 0) := by
      have := (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hcast
      exact this
    have h2 : Tendsto (fun m : ℕ => (log (5 / 2) - log π / 2) / m) atTop (𝓝 0) :=
      hcast.const_div_atTop _
    have h3 := ((h2.sub (h1.div_const 2)).div_const (log 225)).add_const 1
    rw [zero_div, sub_zero, zero_div, zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm : (0 : ℝ) < m := by exact_mod_cast hm
    have h4 : log (5 / (2 * √(π * m)) * 225 ^ m) =
        log (5 / 2) - log π / 2 - log m / 2 + m * log 225 := by
      rw [log_mul (by positivity) (by positivity), log_pow,
        show 5 / (2 * √(π * m)) = 5 / 2 / √(π * m) by field_simp, log_div (by norm_num)
          (by positivity), log_sqrt (by positivity), log_mul pi_ne_zero hm.ne']
      ring
    rw [h4]
    field_simp

/-! ### One form: the order of the variance -/

/-- `v_d ≍ d³`. The bounds hold for all `d ≥ 3`. For `d = 1` the sum is empty and `v_1 = 0`. -/
theorem varV_bounds {d : ℕ} (hd3 : 3 ≤ d) :
    1 / 60000 * (d : ℝ) ^ 3 ≤ varV d ∧ varV d ≤ (d : ℝ) ^ 3 := by
  have hd0 : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  constructor
  · have hnn (p : ℕ × ℕ) : 0 ≤ (pairMult d p : ℝ) *
        ((p.1 : ℝ) ^ 2 * p.2 ^ 2 / ((p.1 : ℝ) ^ 2 + p.2 ^ 2) ^ 2) := by positivity
    by_cases hd16 : d < 16
    · -- one term is enough
      have hd16 : (d : ℝ) ≤ 16 := by exact_mod_cast hd16.le
      have h1 : (1, 2) ∈ oddPairs d := mem_oddPairs.2 ⟨le_rfl, by simp, hd3, by decide⟩
      refine le_trans ?_ (single_le_sum (fun p _ => hnn p) h1)
      have h2 : (1 : ℝ) ≤ pairMult d (1, 2) := by
        exact_mod_cast Nat.le_add_left 1 _
      have h3 : (d : ℝ) ^ 3 ≤ 16 ^ 3 := by gcongr
      norm_num at h3 ⊢
      nlinarith
    · -- the pairs `(a, a + 2b + 1)` with `K < a ≤ 2K`, `0 ≤ b < K` for `K = ⌊d/8⌋`
      set K := d / 8 with hK
      let f (q : ℕ × ℕ) : ℕ × ℕ := (q.1, q.1 + 2 * q.2 + 1)
      have hf : Set.InjOn f (Icc (K + 1) (2 * K) ×ˢ range K : Finset (ℕ × ℕ)) := by
        rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
        simp only [f, Prod.mk.injEq] at h
        exact Prod.ext h.1 (by simp only; omega)
      have hsub : (Icc (K + 1) (2 * K) ×ˢ range K).image f ⊆ oddPairs d := by
        intro p hp
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 hp
        simp only [mem_product, mem_Icc, mem_range] at hab
        refine mem_oddPairs.2 ⟨?_, ?_, ?_, ?_⟩ <;> simp only [f, Nat.odd_iff] <;> omega
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hnn p)
      rw [sum_image hf]
      have hterm : ∀ q ∈ Icc (K + 1) (2 * K) ×ˢ range K, (d : ℝ) / 8 * (1 / 25) ≤
          (pairMult d (f q) : ℝ) *
            (((f q).1 : ℝ) ^ 2 * (f q).2 ^ 2 / (((f q).1 : ℝ) ^ 2 + (f q).2 ^ 2) ^ 2) := by
        rintro ⟨a, b⟩ hab
        simp only [mem_product, mem_Icc, mem_range] at hab
        simp only [f]
        refine mul_le_mul ?_ ?_ (by norm_num) (Nat.cast_nonneg _)
        · rw [div_le_iff₀ (by norm_num)]
          have : d ≤ pairMult d (a, a + 2 * b + 1) * 8 := by
            simp only [pairMult]
            omega
          exact_mod_cast this
        · set v := a + 2 * b + 1 with hv
          have ha : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
          have h1 : (a : ℝ) ≤ v := by exact_mod_cast (show a ≤ v by omega)
          have h2 : (v : ℝ) ≤ 4 * a := by exact_mod_cast (show v ≤ 4 * a by omega)
          have hv0 : (0 : ℝ) < v := ha.trans_le h1
          rw [le_div_iff₀ (by positivity), ← mul_pow]
          have h3 : (a : ℝ) ^ 2 + v ^ 2 ≤ 5 * (a * v) := by nlinarith
          have h4 : ((a : ℝ) ^ 2 + v ^ 2) ^ 2 ≤ (5 * (a * v)) ^ 2 := by gcongr
          linarith
      refine le_trans ?_ (card_nsmul_le_sum _ _ _ hterm)
      rw [card_product, card_range, Nat.card_Icc, show 2 * K + 1 - (K + 1) = K by omega,
        nsmul_eq_mul]
      have h1 : (d : ℝ) ≤ 16 * K := by exact_mod_cast (show d ≤ 16 * K by omega)
      have h2 : (d : ℝ) * d ≤ (16 * K) * (16 * K) := by gcongr
      push_cast
      nlinarith
  · have h1 : ∀ p ∈ oddPairs d, (pairMult d p : ℝ) *
        ((p.1 : ℝ) ^ 2 * p.2 ^ 2 / ((p.1 : ℝ) ^ 2 + p.2 ^ 2) ^ 2) ≤ d := by
      intro p hp
      have h2 : (p.1 : ℝ) ^ 2 * p.2 ^ 2 / ((p.1 : ℝ) ^ 2 + p.2 ^ 2) ^ 2 ≤ 1 := by
        refine div_le_one_of_le₀ ?_ (by positivity)
        nlinarith [sq_nonneg ((p.1 : ℝ) ^ 2), sq_nonneg ((p.2 : ℝ) ^ 2),
          mul_nonneg (sq_nonneg (p.1 : ℝ)) (sq_nonneg (p.2 : ℝ))]
      have h3 : (pairMult d p : ℝ) ≤ d := by
        have := mem_oddPairs.1 hp
        exact_mod_cast (show pairMult d p ≤ d by simp only [pairMult]; omega)
      calc _ ≤ (d : ℝ) * 1 := by gcongr
        _ = d := mul_one _
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    have h4 : #(oddPairs d) ≤ d * d := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]
    rw [nsmul_eq_mul]
    calc ((#(oddPairs d) : ℕ) : ℝ) * d ≤ ((d * d : ℕ) : ℝ) * d := by gcongr
      _ = (d : ℝ) ^ 3 := by push_cast; ring

/-! ### One form: the logarithm -/

theorem card_oddPairs_le (d : ℕ) : #(oddPairs d) ≤ d * d := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]

theorem pairMult_le {d : ℕ} {p : ℕ × ℕ} (hp : p ∈ oddPairs d) : pairMult d p ≤ d := by
  have := mem_oddPairs.1 hp
  simp only [pairMult]
  omega

/-- The degree `b_d = d³/24 + O(d²)`. -/
theorem abs_degG_sub_le {d : ℕ} (hd : Odd d) :
    |(degG d : ℝ) - (d : ℝ) ^ 3 / 24| ≤ 3 * (d : ℝ) ^ 2 := by
  have h1 : (d + 3).choose 3 = 4 * (axisCount d + degG d) := by
    rw [← torusRank_two_odd hd, ← two_mul_card_weightIndex, card_weightIndex_two_odd hd]
    ring
  have h2 := six_mul_choose_three (d + 1)
  rw [show d + 1 + 2 = d + 3 by ring, h1] at h2
  have h3 : axisCount d ≤ d * d := by
    refine (sum_le_card_nsmul _ _ d fun u hu => ?_).trans ?_
    · have := mem_Icc.1 (mem_filter.1 hu).1
      omega
    · rw [smul_eq_mul]
      refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
      rw [Nat.card_Icc, Nat.add_sub_cancel]
  have h4 : (6 * (4 * ((axisCount d : ℝ) + degG d))) = (d + 3) * (d + 1 + 1) * (d + 1) := by
    exact_mod_cast h2
  have h5 : (axisCount d : ℝ) ≤ d * d := by exact_mod_cast h3
  have h6 : (1 : ℝ) ≤ d := by exact_mod_cast hd.pos
  have h7 : (0 : ℝ) ≤ axisCount d := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> nlinarith

/-- `∑_{u ≤ d} log(d/u) ≤ d`. -/
theorem sum_log_div_le {d : ℕ} (hd : 0 < d) : ∑ u ∈ Icc 1 d, (log d - log u) ≤ d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∑ u ∈ Icc 1 d, log (u : ℝ) = log (d.factorial : ℝ) := by
    rw [← Finset.prod_Ico_id_eq_factorial, Ico_add_one_right_eq_Icc, Nat.cast_prod, log_prod]
    intro u hu
    have := (mem_Icc.1 hu).1
    exact_mod_cast (by omega : u ≠ 0)
  have h2 := log_le_log (by positivity) (pow_div_factorial_le_exp (d : ℝ) hd0.le d)
  rw [log_exp, log_div (by positivity) (by positivity), log_pow] at h2
  rw [sum_sub_distrib, h1, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  exact h2

/-- `log(c_d g_d(1)) = d³ log d / 12 + O(d³)`. -/
theorem abs_log_factorC_mul_eval_sub_le {d : ℕ} (hd : Odd d) :
    |log ((factorC d * (polyG d).eval 1 : ℕ) : ℝ) - (d : ℝ) ^ 3 * log d / 12| ≤
      10 * (d : ℝ) ^ 3 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.pos
  have hd0 : (0 : ℝ) < d := by linarith
  have hl0 : 0 ≤ log d := log_nonneg hd1
  have hl1 : log d ≤ d := (log_le_sub_one_of_pos hd0).trans (by linarith)
  have hC : log (factorC d : ℝ) = ∑ u ∈ Icc 1 d with Odd u, ((d - u + 2 : ℕ) : ℝ) * log u := by
    rw [factorC, Nat.cast_prod, log_prod]
    · exact sum_congr rfl fun u _ => by rw [Nat.cast_pow, log_pow]
    · intro u hu
      have := (mem_Icc.1 (mem_filter.1 hu).1).1
      exact_mod_cast pow_ne_zero _ (by omega : u ≠ 0)
  have hG : log (((polyG d).eval 1 : ℕ) : ℝ) =
      ∑ p ∈ oddPairs d, (pairMult d p : ℝ) * log ((p.1 : ℝ) ^ 2 + p.2 ^ 2) := by
    rw [polyG, Polynomial.eval_prod, Nat.cast_prod, log_prod]
    · refine sum_congr rfl fun p _ => ?_
      simp
    · intro p hp
      have := (sq_add_sq_pos hp).ne'
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, mul_one, Nat.cast_pow, Nat.cast_add]
      exact pow_ne_zero _ this
  -- the bounds for `log c_d`
  have hC0 : 0 ≤ log (factorC d : ℝ) := log_natCast_nonneg _
  have hC1 : log (factorC d : ℝ) ≤ 3 * d ^ 3 := by
    rw [hC]
    have h1 : ∀ u ∈ ({u ∈ Icc 1 d | Odd u} : Finset ℕ), ((d - u + 2 : ℕ) : ℝ) * log u ≤
        3 * d * d := by
      intro u hu
      have h := mem_Icc.1 (mem_filter.1 hu).1
      have hu1 : (0 : ℝ) < u := by exact_mod_cast h.1
      have h2 : log (u : ℝ) ≤ d :=
        (log_le_log hu1 (by exact_mod_cast h.2)).trans hl1
      have h3 : ((d - u + 2 : ℕ) : ℝ) ≤ 3 * d := by exact_mod_cast (by omega : d - u + 2 ≤ 3 * d)
      exact mul_le_mul h3 h2 (log_natCast_nonneg _) (by positivity)
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    have h4 : ((#({u ∈ Icc 1 d | Odd u} : Finset ℕ) : ℕ) : ℝ) ≤ d := by
      exact_mod_cast (card_filter_le _ _).trans (by simp)
    rw [nsmul_eq_mul]
    calc _ ≤ (d : ℝ) * (3 * d * d) := by gcongr
      _ = _ := by ring
  -- the bounds for `log g_d(1)`
  have hG1 : log (((polyG d).eval 1 : ℕ) : ℝ) ≤ 2 * log d * degG d := by
    rw [hG, degG, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun p hp => ?_
    have h := mem_oddPairs.1 hp
    have h1 : (p.1 : ℝ) ^ 2 + p.2 ^ 2 ≤ d ^ 2 := by
      have h2 : (p.1 : ℝ) + p.2 ≤ d := by exact_mod_cast h.2.2.1
      have h3 : ((p.1 : ℝ) + p.2) ^ 2 ≤ d ^ 2 := by gcongr
      have h4 : (0 : ℝ) ≤ p.1 * p.2 := by positivity
      nlinarith
    have h2 := log_le_log (sq_add_sq_pos hp) h1
    rw [log_pow] at h2
    push_cast at h2
    rw [mul_comm (2 * log (d : ℝ))]
    gcongr
  have hG2 : 2 * log d * degG d - 2 * d ^ 3 ≤ log (((polyG d).eval 1 : ℕ) : ℝ) := by
    have h1 : 2 * log d * degG d - log (((polyG d).eval 1 : ℕ) : ℝ) ≤
        ∑ p ∈ oddPairs d, (d : ℝ) * (2 * (log d - log p.1)) := by
      rw [hG, degG, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun p hp => ?_
      have h := mem_oddPairs.1 hp
      have hp1 : (0 : ℝ) < p.1 := by exact_mod_cast h.1
      have h2 := log_le_log (by positivity) (le_add_of_nonneg_right (sq_nonneg (p.2 : ℝ)) :
        (p.1 : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 + p.2 ^ 2)
      rw [log_pow] at h2
      push_cast at h2
      have h3 : log (p.1 : ℝ) ≤ log d := log_le_log hp1 (by exact_mod_cast (by omega : p.1 ≤ d))
      have h4 : (pairMult d p : ℝ) ≤ d := by exact_mod_cast pairMult_le hp
      calc _ = (pairMult d p : ℝ) * (2 * log d - log ((p.1 : ℝ) ^ 2 + p.2 ^ 2)) := by ring
        _ ≤ (pairMult d p : ℝ) * (2 * (log d - log p.1)) := by
          gcongr
          linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by linarith)
    have h2 : ∑ p ∈ oddPairs d, (d : ℝ) * (2 * (log d - log p.1)) ≤
        ∑ p ∈ Icc 1 d ×ˢ Icc 1 d, (d : ℝ) * (2 * (log d - log p.1)) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ => ?_
      have h := mem_Icc.1 (mem_product.1 hp).1
      have hp1 : (0 : ℝ) < p.1 := by exact_mod_cast h.1
      have h3 : log (p.1 : ℝ) ≤ log d := log_le_log hp1 (by exact_mod_cast h.2)
      exact mul_nonneg hd0.le (by linarith)
    have h3 : ∑ p ∈ Icc 1 d ×ˢ Icc 1 d, (d : ℝ) * (2 * (log d - log p.1)) =
        2 * d ^ 2 * ∑ u ∈ Icc 1 d, (log d - log u) := by
      rw [sum_product, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      dsimp only
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring
    have h4 := sum_log_div_le hd.pos
    have h5 : 2 * (d : ℝ) ^ 2 * ∑ u ∈ Icc 1 d, (log d - log u) ≤ 2 * d ^ 2 * d := by gcongr
    nlinarith
  -- the degree of `g_d`
  have hdeg : |2 * log d * degG d - (d : ℝ) ^ 3 * log d / 12| ≤ 6 * (d : ℝ) ^ 3 := by
    rw [show 2 * log d * degG d - (d : ℝ) ^ 3 * log d / 12 =
      2 * log d * (degG d - (d : ℝ) ^ 3 / 24) by ring, abs_mul, abs_of_nonneg (by positivity)]
    calc 2 * log d * |(degG d : ℝ) - (d : ℝ) ^ 3 / 24| ≤ 2 * d * (3 * d ^ 2) := by
          gcongr
          exact abs_degG_sub_le hd
      _ = 6 * d ^ 3 := by ring
  have hpos := factorC_mul_eval_pos d
  have h1 : (factorC d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_mul_pos_right hpos).ne'
  have h2 : (((polyG d).eval 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_mul_pos_left hpos).ne'
  rw [Nat.cast_mul, log_mul h1 h2]
  rw [abs_le] at hdeg ⊢
  constructor <;> linarith [hdeg.1, hdeg.2, pow_nonneg hd0.le 3]

/-- `log √(2/(π v_d)) = O(d³)`. -/
theorem abs_log_sqrt_varV_le {d : ℕ} (hd : 3 ≤ d) :
    |log √(2 / (π * varV d))| ≤ 30 * (d : ℝ) ^ 3 := by
  obtain ⟨hv1, hv2⟩ := varV_bounds hd
  have hd : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h7 : 27 ≤ (d : ℝ) ^ 3 := by
    calc (27 : ℝ) = 3 ^ 3 := by norm_num
      _ ≤ (d : ℝ) ^ 3 := by gcongr
  have hv0 : 0 < varV d := lt_of_lt_of_le (by positivity) hv1
  have hl1 : log (d : ℝ) ≤ d := (log_le_sub_one_of_pos hd0).trans (by linarith)
  have hle : √(2 / (π * varV d)) ≤ 60000 := by
    rw [sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
    have : 1 / 60000 ≤ varV d := le_trans (by linarith) hv1
    nlinarith [pi_gt_three]
  have hge : ((d : ℝ) ^ 3)⁻¹ ≤ √(2 / (π * varV d)) := by
    refine le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by positivity), inv_pow, inv_mul_le_iff₀ (by positivity)]
    calc π * varV d ≤ 4 * (d : ℝ) ^ 3 := mul_le_mul pi_le_four hv2 hv0.le (by norm_num)
      _ ≤ _ := by nlinarith
  have h0 : 0 < √(2 / (π * varV d)) := by positivity
  rw [abs_le]
  constructor
  · have h8 := log_le_log (by positivity) hge
    rw [log_inv, log_pow] at h8
    have h9 : (d : ℝ) ≤ (d : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    push_cast at h8
    linarith
  · have h8 := log_le_log h0 hle
    have h9 : log (60000 : ℝ) ≤ 12 := by
      have : (60000 : ℝ) ≤ 2.7 ^ 12 := by norm_num
      have h10 := log_le_log (by norm_num) this
      rw [log_pow] at h10
      have h11 : log (2.7 : ℝ) ≤ 1 := by
        rw [log_le_iff_le_exp (by norm_num)]
        linarith [exp_one_gt_d9]
      push_cast at h10
      linarith
    linarith

theorem realCountMain_one_form (d : ℕ) : realCountMain (fun _ : Fin 1 => d) =
    √(2 / (π * varV d)) * ((factorC d * (polyG d).eval 1 : ℕ) : ℝ) := by
  simp [realCountMain, varSum]

/-- The logarithm of the right side of Theorem D for one form is `d³ log d / 12 + O(d³)`. -/
theorem abs_log_realCountMain_sub_le {d : ℕ} (hd : Odd d) (hd3 : 3 ≤ d) :
    |log (realCountMain (fun _ : Fin 1 => d)) - 1 / 12 * (d : ℝ) ^ 3 * log d| ≤
      40 * (d : ℝ) ^ 3 := by
  have hv0 : 0 < varV d := lt_of_lt_of_le (by positivity) (varV_bounds hd3).1
  have h4 : (0 : ℝ) < (factorC d * (polyG d).eval 1 : ℕ) := by
    exact_mod_cast factorC_mul_eval_pos d
  have h5 := abs_log_factorC_mul_eval_sub_le hd
  have h6 := abs_log_sqrt_varV_le hd3
  rw [realCountMain_one_form, log_mul (by positivity) h4.ne']
  rw [abs_le] at h5 h6 ⊢
  constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]

/-- The odd degrees `d → ∞`. -/
def oddToInfty : Filter ℕ := atTop ⊓ 𝓟 {d | Odd d}

theorem tendsto_cast_oddToInfty : Tendsto (fun d : ℕ => (d : ℝ)) oddToInfty atTop :=
  tendsto_natCast_atTop_atTop.mono_left inf_le_left

theorem eventually_odd : ∀ᶠ d in oddToInfty, Odd d :=
  (eventually_principal.2 fun _ h => h : ∀ᶠ d in 𝓟 {d : ℕ | Odd d}, Odd d).filter_mono
    inf_le_right

/-- If `|x - h| ≤ C y`, `h = c y l` and `l → ∞`, then `x ~ h`. -/
theorem tendsto_div_of_abs_sub_le {α : Type*} {L : Filter α} {x y l : α → ℝ} {c C : ℝ} (hc : 0 < c)
    (hl : Tendsto l L atTop) (hy : ∀ᶠ a in L, 0 < y a)
    (h : ∀ᶠ a in L, |x a - c * y a * l a| ≤ C * y a) :
    Tendsto (fun a => x a / (c * y a * l a)) L (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun a => C / c / l a) L (𝓝 0) := hl.const_div_atTop _
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h2
  filter_upwards [hy, h, hl.eventually_gt_atTop 0] with a h3 h4 h5
  have h6 : 0 < c * y a * l a := by positivity
  rw [norm_eq_abs, div_sub_one h6.ne', abs_div, abs_of_pos h6, div_div,
    div_le_div_iff₀ h6 (by positivity)]
  calc _ ≤ C * y a * (c * l a) := by gcongr
    _ = _ := by ring

/-- For one form of odd degree `d → ∞`, `log N_ℝ(d) ~ d³ log d / 12`. -/
theorem log_realCountCoeff_one_form :
    Tendsto (fun d : ℕ => log (realCountCoeff (fun _ : Fin 1 => d) : ℝ) /
      (1 / 12 * (d : ℝ) ^ 3 * log d)) oddToInfty (𝓝 1) := by
  have hcast := tendsto_cast_oddToInfty
  have hlog : Tendsto (fun d : ℕ => log (d : ℝ)) oddToInfty atTop := tendsto_log_atTop.comp hcast
  have hge3 : ∀ᶠ d : ℕ in oddToInfty, 3 ≤ d :=
    (hcast.eventually_ge_atTop 3).mono fun d hd => by exact_mod_cast hd
  have h3 : Tendsto (fun d : ℕ => (d : ℝ) ^ 3) oddToInfty atTop :=
    (tendsto_pow_atTop (by norm_num)).comp hcast
  have h1 : Tendsto (fun d : ℕ => (⟨1, fun _ => d⟩ : Σ m : ℕ, Fin m → ℕ)) oddToInfty
      sigmaToInfty := by
    have hv : Tendsto varV oddToInfty atTop := by
      have h5 : Tendsto (fun d : ℕ => 1 / 60000 * (d : ℝ) ^ 3) oddToInfty atTop :=
        h3.const_mul_atTop (by norm_num)
      exact tendsto_atTop_mono' _ (hge3.mono fun d hd => (varV_bounds hd).1) h5
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 (hv.congr fun d => ?_),
      tendsto_principal.2 (eventually_odd.mono fun d h _ => h)⟩
    simp [varSum]
  have h2 : Tendsto (fun d : ℕ => (realCountCoeff (fun _ : Fin 1 => d) : ℝ) /
      realCountMain (fun _ : Fin 1 => d)) oddToInfty (𝓝 1) := by
    refine (theorem_D_tendsto.comp h1).congr fun d => ?_
    rw [Function.comp_apply]
  have h4 : Tendsto (fun d : ℕ => 1 / 12 * (d : ℝ) ^ 3 * log d) oddToInfty atTop :=
    (h3.const_mul_atTop (by norm_num)).atTop_mul_atTop₀ hlog
  have h5 : Tendsto (fun d : ℕ => log (realCountMain (fun _ : Fin 1 => d)) /
      (1 / 12 * (d : ℝ) ^ 3 * log d)) oddToInfty (𝓝 1) := by
    refine tendsto_div_of_abs_sub_le (y := fun d : ℕ => (d : ℝ) ^ 3) (C := 40) (by norm_num) hlog
      (h3.eventually_gt_atTop 0) ?_
    filter_upwards [hge3, eventually_odd] with d hd ho
    exact abs_log_realCountMain_sub_le ho hd
  refine tendsto_log_div_of_quotient h2 ?_ h4 h5
  filter_upwards [hge3] with d hd
  have hv0 : 0 < varV d := lt_of_lt_of_le (by positivity) (varV_bounds hd).1
  have h6 : (0 : ℝ) < (factorC d * (polyG d).eval 1 : ℕ) := by
    exact_mod_cast factorC_mul_eval_pos d
  rw [realCountMain_one_form]
  positivity

end SymRestr
