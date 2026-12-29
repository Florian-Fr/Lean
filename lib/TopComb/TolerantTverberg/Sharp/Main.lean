module

public import TopComb.TolerantTverberg.Hyperplanes.Main
public import TopComb.TolerantTverberg.Sharp.LineCase
public import TopComb.TolerantTverberg.Sharp.LowerBound
public import TopComb.TolerantTverberg.Sharp.WitnessFamilies

/-!
# The order of the error term of `N_top(r, d, t)`

Theorem 1.3 of the paper, for `r ≥ 2` and `d ≥ 1`:

* `TopComb.TolerantTverberg.exists_forall_isTolerant_of_lt_sub_rpow`: every continuous map from the
  simplex on `n` vertices to `ℝ^d` has an `r`-partition that has tolerance `t` for all
  `t < n / r - C n^(1/2 - 1/(2d))`;
* `TopComb.TolerantTverberg.exists_topNumber_bounds`:
  `r t + c t^(1/2 - 1/(2d)) ≤ N_top(r, d, t) ≤ r t + C t^(1/2 - 1/(2d))` for all `t ≥ 1`.

The upper bound holds for the number `N_hyp(t, d, r)` for hyperplanes too (Corollary 1.4,
`exists_hypNumber_le`).

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206.
-/

@[expose] public section

namespace TopComb.TolerantTverberg

variable {r d : ℕ}

theorem alpha_nonneg (hd : 1 ≤ d) : 0 ≤ alpha d := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold alpha
  linarith

theorem alpha_le_half (d : ℕ) : alpha d ≤ 1 / 2 := by
  have : 0 ≤ 1 / (2 * (d : ℝ)) := by positivity
  unfold alpha
  linarith

/-- The case `d = 1` of the first statement of Theorem 1.3, with the constant `2`. -/
theorem exists_forall_isTolerant_line {V : Type*} [Fintype V] (hr : 1 ≤ r)
    {f : (V → ℝ) → Fin 1 → ℝ} (hf : ContinuousOn f (simplex V)) :
    ∃ c : V → Fin r, ∀ t : ℕ, (t : ℝ) < Fintype.card V / r - 2 → IsTolerant f c t := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  set B : ℝ := Fintype.card V / r - 2 with hB
  rcases Nat.eq_zero_or_pos ⌈B⌉₊ with h0 | h0
  · refine ⟨fun _ => ⟨0, hr⟩, fun t ht => ?_⟩
    exact absurd (Nat.lt_ceil.2 ht) (h0 ▸ Nat.not_lt_zero t)
  · have h1 : ((⌈B⌉₊ - 1 : ℕ) : ℝ) < B := Nat.lt_ceil.1 (Nat.sub_lt h0 one_pos)
    have h2 : r * (⌈B⌉₊ - 1) + 2 * r ≤ Fintype.card V := by
      rw [hB, lt_sub_iff_add_lt, lt_div_iff₀ hr0] at h1
      have h3 : (r : ℝ) * ((⌈B⌉₊ - 1 : ℕ) : ℝ) + 2 * r ≤ Fintype.card V := by
        rw [hB]
        linarith
      exact_mod_cast h3
    obtain ⟨c, hc⟩ := (guarantees_line hr (⌈B⌉₊ - 1)).exists_isTolerant hr (V := V) (by omega) hf
    exact ⟨c, fun t ht => hc.anti (Nat.le_sub_one_of_lt (Nat.lt_ceil.2 ht))⟩

/-- **Theorem 1.3 of arXiv:2612.30206, first statement.** For `r ≥ 2` and `d ≥ 1` there is a
constant `C` such that every continuous map from the simplex on `n` vertices to `ℝ^d` has an
`r`-partition that has tolerance `t` for all `t < n / r - C n^(1/2 - 1/(2d))`. -/
theorem exists_forall_isTolerant_of_lt_sub_rpow (hr : 2 ≤ r) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (f : (V → ℝ) → Fin d → ℝ),
    ContinuousOn f (simplex V) →
    ∃ c : V → Fin r, ∀ t : ℕ,
      (t : ℝ) < Fintype.card V / r - C * (Fintype.card V : ℝ) ^ alpha d → IsTolerant f c t := by
  rcases hd.eq_or_lt with rfl | hd2
  · refine ⟨2, two_pos, fun V _ f hf => ?_⟩
    obtain ⟨c, hc⟩ := exists_forall_isTolerant_line (r := r) (by omega) hf
    exact ⟨c, fun t ht => hc t (by simpa [alpha] using ht)⟩
  · obtain ⟨C, hC, H⟩ := exists_forall_isTolerant_of_finitely_many_maps hr hd2 1
    refine ⟨C, hC, fun V _ f hf => ?_⟩
    obtain ⟨c, hc⟩ := H V (fun _ => f) fun _ => hf
    exact ⟨c, hc 0⟩

/-- **Theorem 1.3, upper bound:** `N_top(r, d, t) ≤ r t + C t^(1/2 - 1/(2d))` for all `t ≥ 1`. -/
theorem exists_topNumber_le_mul_add_rpow (hr : 2 ≤ r) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t → topNumber r d t ≤ r * t + C * (t : ℝ) ^ alpha d := by
  obtain ⟨C, hC, H⟩ := exists_forall_isTolerant_of_lt_sub_rpow hr hd
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  set A : ℝ := (C * r) ^ 2 with hA
  have hA0 : 0 < A := by positivity
  set D : ℝ := A + r + 2 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨D + 1, by positivity, fun t ht => ?_⟩
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hα0 := alpha_nonneg hd
  set a : ℝ := (t : ℝ) ^ alpha d with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow ht1 hα0
  have hat : a ≤ t := by
    refine (Real.rpow_le_rpow_of_exponent_le ht1 ?_).trans_eq (Real.rpow_one _)
    linarith [alpha_le_half d]
  set m := ⌈D * a⌉₊ with hm
  have hm1 : D * a ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ D * a + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  -- the error term for `n = r t + m`
  have h1 : ((r * t + m : ℕ) : ℝ) ^ alpha d ≤ √(r + D + 1) * a := by
    calc ((r * t + m : ℕ) : ℝ) ^ alpha d ≤ ((r + D + 1) * t) ^ alpha d := by
          refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hα0
          push_cast
          nlinarith
      _ = (r + D + 1) ^ alpha d * a := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (r + D + 1) ^ (1 / 2 : ℝ) * a := by
          gcongr
          · linarith
          · exact alpha_le_half d
      _ = _ := by rw [Real.sqrt_eq_rpow]
  have h2 : C * r * √(r + D + 1) < D := by
    refine lt_of_pow_lt_pow_left₀ 2 hD0.le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), ← hA, hD]
    nlinarith
  have h3 : Guarantees r d t (r * t + m) := by
    intro f hf
    obtain ⟨c, hc⟩ := H (Fin (r * t + m)) f hf
    refine ⟨c, hc t ?_⟩
    rw [Fintype.card_fin, lt_sub_iff_add_lt, lt_div_iff₀ hr0]
    have h4 : C * ((r * t + m : ℕ) : ℝ) ^ alpha d * r ≤ C * (√(r + D + 1) * a) * r := by gcongr
    have h5 : C * r * √(r + D + 1) * a < D * a := by gcongr
    have h6 : ((r * t + m : ℕ) : ℝ) = r * t + m := by push_cast; rfl
    linarith
  calc (topNumber r d t : ℝ) ≤ (r * t + m : ℕ) := by exact_mod_cast h3.topNumber_le
    _ = r * t + m := by push_cast; rfl
    _ ≤ _ := by linarith

/-- **Theorem 1.3 of arXiv:2612.30206, second statement:**
`N_top(r, d, t) = r t + Θ(t^(1/2 - 1/(2d)))` for fixed `r ≥ 2` and `d ≥ 1`. -/
theorem exists_topNumber_bounds (hr : 2 ≤ r) (hd : 1 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ ∀ t : ℕ, 1 ≤ t → r * t + c * (t : ℝ) ^ alpha d ≤ topNumber r d t ∧
      topNumber r d t ≤ r * t + C * (t : ℝ) ^ alpha d := by
  obtain ⟨c, hc, h1⟩ := exists_mul_add_rpow_le_topNumber hr hd
  obtain ⟨C, -, h2⟩ := exists_topNumber_le_mul_add_rpow hr hd
  exact ⟨c, C, hc, fun t ht => ⟨h1 t ht, h2 t ht⟩⟩

/-- **Corollary 1.4 of arXiv:2612.30206, second statement:**
`N_hyp(t, d, r) ≤ r t + C t^(1/2 - 1/(2d))` for all `t ≥ 1`. The case `d = 1` is included. -/
theorem exists_hypNumber_le (hr : 2 ≤ r) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t → hypNumber r d t ≤ r * t + C * (t : ℝ) ^ alpha d := by
  obtain ⟨C, hC, H⟩ := exists_topNumber_le_mul_add_rpow hr hd
  exact ⟨C, hC, fun t ht => le_trans (by exact_mod_cast hypNumber_le_topNumber r d t) (H t ht)⟩

end TopComb.TolerantTverberg
