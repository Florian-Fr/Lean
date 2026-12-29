module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Scales for the choice of packets

The inequalities between the parameters in the proof of the packing bound for color fibers. In a
set of `m` sites the words are covered by balls of radius
`T = m min {1, (h / (A m ^ (1 - 1 / d))) ^ (d / lam)}` (`packetRadius`), and a packet is chosen
among `w` remaining sites at the scale `δ ≥ D₀ T ^ (lam / d) w ^ (-(1 + lam) / d)`.

* `div_packetRadius_pow_le`: the number of balls is bounded by the last factor of the packing
  condition;
* `packetRadius_rpow_mul_le`: the sum of the scales is at most a small multiple of `h`;
* `profile_count_lt`: a `δ`-separated set of the remaining sites has fewer than `w / (2 J)` points;
* `sum_rpow_neg_le`: a bound for the sum of the powers of `w`;
* `exists_decreasing_bound`, `card_le_two_mul_card_good`: the decreasing rearrangement of the
  exceptional probabilities, and the sites at which all probabilities are small.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Section 5.2.
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg

/-! ### The radius of the balls -/

/-- The radius `T` of the balls of words in Section 5.2 of arXiv:2612.30206. -/
noncomputable def packetRadius (d : ℕ) (lam A m h : ℝ) : ℝ :=
  m * min 1 ((h / (A * m ^ (1 - 1 / (d : ℝ)))) ^ (d / lam))

section Radius

variable {d : ℕ} {lam A m h : ℝ}

theorem packetRadius_pos (hA : 0 < A) (hm : 0 < m) (hh : 0 < h) :
    0 < packetRadius d lam A m h :=
  mul_pos hm (lt_min one_pos (by positivity))

theorem packetRadius_le (hm : 0 ≤ m) : packetRadius d lam A m h ≤ m :=
  mul_le_of_le_one_right hm (min_le_left _ _)

/-- The number of balls of radius `T` is at most the last factor of the packing condition. -/
theorem div_packetRadius_pow_le (hA : 1 ≤ A) (hm : 0 < m) (hh : 0 < h) (hlam : 0 < lam)
    {v E : ℕ} (hE : d * v / lam ≤ E) :
    (m / packetRadius d lam A m h) ^ v ≤ A ^ E * max 1 (m ^ (1 - 1 / (d : ℝ)) / h) ^ E := by
  have hA0 : 0 < A := one_pos.trans_le hA
  set k : ℝ := m ^ (1 - 1 / (d : ℝ)) with hk
  have hk0 : 0 < k := by positivity
  set z : ℝ := A * max 1 (k / h) with hz
  have hz1 : 1 ≤ z := one_le_mul_of_one_le_of_one_le hA (le_max_left _ _)
  have hz0 : 0 < z := one_pos.trans_le hz1
  have hp : (0 : ℝ) ≤ d / lam := by positivity
  have h1 : z⁻¹ ≤ h / (A * k) := by
    rw [inv_le_comm₀ hz0 (by positivity), inv_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hA0.le
  have h2 : (z ^ (d / lam : ℝ))⁻¹ ≤ min 1 ((h / (A * k)) ^ (d / lam : ℝ)) := by
    refine le_min (inv_le_one_of_one_le₀ (Real.one_le_rpow hz1 hp)) ?_
    rw [← Real.inv_rpow hz0.le]
    exact Real.rpow_le_rpow (by positivity) h1 hp
  have h3 : m / packetRadius d lam A m h ≤ z ^ (d / lam : ℝ) := by
    rw [packetRadius, ← hk, div_mul_eq_div_div, div_self hm.ne', one_div]
    exact inv_le_of_inv_le₀ (by positivity) h2
  calc (m / packetRadius d lam A m h) ^ v ≤ (z ^ (d / lam : ℝ)) ^ v :=
        pow_le_pow_left₀ (div_pos hm (packetRadius_pos hA0 hm hh)).le h3 v
    _ = z ^ (d * v / lam : ℝ) := by
        rw [← Real.rpow_mul_natCast hz0.le]
        ring_nf
    _ ≤ z ^ (E : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1 hE
    _ = _ := by rw [Real.rpow_natCast, hz, mul_pow]

/-- With this radius the sum of the scales is a small multiple of `h`. -/
theorem packetRadius_rpow_mul_le (hA : 0 < A) (hm : 0 < m) (hh : 0 < h) (hd : 0 < d)
    (hlam : 0 < lam) :
    packetRadius d lam A m h ^ (lam / d) * m ^ (1 - (1 + lam) / d) ≤ h / A := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set k : ℝ := m ^ (1 - 1 / (d : ℝ)) with hk
  have hk0 : 0 < k := by positivity
  have h1 : packetRadius d lam A m h ≤ m * (h / (A * k)) ^ (d / lam : ℝ) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hm.le
  have h2 : packetRadius d lam A m h ^ (lam / d) ≤ m ^ (lam / d) * (h / (A * k)) := by
    refine (Real.rpow_le_rpow (packetRadius_pos hA hm hh).le h1 (by positivity)).trans_eq ?_
    rw [Real.mul_rpow hm.le (by positivity), ← Real.rpow_mul (by positivity),
      show (d / lam * (lam / d) : ℝ) = 1 by field_simp, Real.rpow_one]
  have h3 : m ^ (lam / d) * m ^ (1 - (1 + lam) / d) = k := by
    rw [← Real.rpow_add hm, hk]
    congr 1
    ring
  calc _ ≤ m ^ (lam / d) * (h / (A * k)) * m ^ (1 - (1 + lam) / d) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = k * (h / (A * k)) := by rw [← h3]; ring
    _ = h / A := by field_simp

end Radius

/-! ### The number of separated sites -/

/-- The bound for the number of profiles of `l ≤ c₁ / δ` words, at a scale
`δ ≥ D₀ T ^ (lam / d) w ^ (-(1 + lam) / d)` with a large constant `D₀`, is smaller than
`w / (2 J)`, in the form in which it is used for a separated set of sites. -/
theorem profile_count_lt {d : ℕ} (hd : 2 ≤ d) {lam C₂ c₁ D₀ J δ T w l : ℝ} (hlam : 0 < lam)
    (hlam1 : lam < 1) (hlam2 : lam ≤ 1 / (d - 1)) (hC₂ : 0 < C₂) (hc₁ : 0 < c₁) (hJ : 0 < J)
    (hD₀ : 1 ≤ D₀) (hD : 4 * J * C₂ * (c₁ ^ (d - 1) + 8 * c₁ ^ d) < D₀) (hT : 1 ≤ T) (hw : 1 ≤ w)
    (hδ : D₀ * (T ^ (lam / d) * w ^ (-((1 + lam) / d))) ≤ δ) (hl0 : 0 ≤ l) (hl : l ≤ c₁ / δ) :
    2 * (C₂ * (l ^ (d - 1) + l ^ d * (8 * T / w) ^ lam)) * (2 * J) < w := by
  have hT0 : 0 < T := one_pos.trans_le hT
  have hw0 : 0 < w := one_pos.trans_le hw
  have hD0 : 0 < D₀ := one_pos.trans_le hD₀
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set S : ℝ := T ^ (lam / d) * w ^ (-((1 + lam) / d)) with hS
  have hS0 : 0 < S := by positivity
  have hl1 : l ≤ c₁ / (D₀ * S) := hl.trans (by gcongr)
  have hSd : S ^ d = T ^ lam * (w ^ lam)⁻¹ * w⁻¹ := by
    rw [hS, mul_pow, ← Real.rpow_mul_natCast hT0.le, ← Real.rpow_mul_natCast hw0.le,
      show lam / d * (d : ℝ) = lam by field_simp,
      show -((1 + lam) / d) * (d : ℝ) = -lam + -1 by field_simp; ring, Real.rpow_add hw0,
      Real.rpow_neg hw0.le, Real.rpow_neg_one, mul_assoc]
  have hSd1 : w⁻¹ ≤ S ^ (d - 1) := by
    have h1 : ((d - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h2 : (1 + lam) * (d - 1) ≤ d := by
      have := (le_div_iff₀ (by linarith)).1 hlam2
      linarith
    rw [hS, mul_pow, ← Real.rpow_mul_natCast hT0.le, ← Real.rpow_mul_natCast hw0.le, h1]
    calc w⁻¹ = 1 * w ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_mul]
      _ ≤ _ := by
        refine mul_le_mul (Real.one_le_rpow hT ?_) (Real.rpow_le_rpow_of_exponent_le hw ?_)
          (by positivity) (by positivity)
        · exact mul_nonneg (by positivity) (by linarith)
        · rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_one hd0]
          exact h2
  have hpow : ∀ n : ℕ, 1 ≤ n → D₀ ≤ D₀ ^ n := fun n hn => le_self_pow₀ hD₀ (by omega)
  have h1 : l ^ (d - 1) ≤ c₁ ^ (d - 1) * w / D₀ := by
    calc l ^ (d - 1) ≤ (c₁ / (D₀ * S)) ^ (d - 1) := pow_le_pow_left₀ hl0 hl1 _
      _ = c₁ ^ (d - 1) / (D₀ ^ (d - 1) * S ^ (d - 1)) := by rw [div_pow, mul_pow]
      _ ≤ c₁ ^ (d - 1) / (D₀ * w⁻¹) := by
        have := hpow (d - 1) (by omega)
        gcongr
      _ = _ := by field_simp
  have h2 : l ^ d * (8 * T / w) ^ lam ≤ 8 * c₁ ^ d * w / D₀ := by
    calc l ^ d * (8 * T / w) ^ lam ≤ (c₁ / (D₀ * S)) ^ d * (8 * T / w) ^ lam :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl0 hl1 _) (by positivity)
      _ = 8 ^ lam * c₁ ^ d * w / D₀ ^ d := by
        rw [div_pow, mul_pow, hSd, Real.div_rpow (by positivity) hw0.le,
          Real.mul_rpow (by norm_num) hT0.le]
        field_simp
      _ ≤ _ := by
        have h3 := hpow d (by omega)
        have h4 : (8 : ℝ) ^ lam ≤ 8 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (x := 8) (by norm_num) hlam1.le
        gcongr
  calc 2 * (C₂ * (l ^ (d - 1) + l ^ d * (8 * T / w) ^ lam)) * (2 * J)
      ≤ 2 * (C₂ * (c₁ ^ (d - 1) * w / D₀ + 8 * c₁ ^ d * w / D₀)) * (2 * J) := by gcongr
    _ = 4 * J * C₂ * (c₁ ^ (d - 1) + 8 * c₁ ^ d) / D₀ * w := by ring
    _ < 1 * w := mul_lt_mul_of_pos_right ((div_lt_one hD0).2 hD) hw0
    _ = w := one_mul w

/-! ### Sums over the number of remaining sites -/

/-- `∑_{w = 1}^m w ^ (-κ) ≤ m ^ (1 - κ) / (1 - κ)` for `0 ≤ κ < 1`. -/
theorem sum_rpow_neg_le {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ < 1) (m : ℕ) :
    ∑ w ∈ Icc 1 m, (w : ℝ) ^ (-κ) ≤ (m : ℝ) ^ (1 - κ) / (1 - κ) := by
  have hp : 0 < 1 - κ := by linarith
  induction m with
  | zero => simp [Real.zero_rpow hp.ne']
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have h1 : ((m : ℝ)) = (m + 1 : ℕ) * (1 + -(1 / ((m + 1 : ℕ) : ℝ))) := by
      field_simp
      push_cast
      ring
    have h2 : (0 : ℝ) ≤ 1 + -(1 / ((m + 1 : ℕ) : ℝ)) := by
      rw [← sub_eq_add_neg, sub_nonneg, div_le_one hm]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have h3 := rpow_one_add_le_one_add_mul_self (s := -(1 / ((m + 1 : ℕ) : ℝ))) (by linarith)
      hp.le (by linarith)
    have h4 : (m : ℝ) ^ (1 - κ) ≤
        ((m + 1 : ℕ) : ℝ) ^ (1 - κ) - (1 - κ) * ((m + 1 : ℕ) : ℝ) ^ (-κ) := by
      conv_lhs => rw [h1]
      rw [Real.mul_rpow hm.le h2]
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
      rw [show -κ = (1 - κ) - 1 by ring, Real.rpow_sub_one hm.ne']
      field_simp
      ring
    calc _ ≤ (m : ℝ) ^ (1 - κ) / (1 - κ) + ((m + 1 : ℕ) : ℝ) ^ (-κ) := by gcongr
      _ ≤ (((m + 1 : ℕ) : ℝ) ^ (1 - κ) - (1 - κ) * ((m + 1 : ℕ) : ℝ) ^ (-κ)) / (1 - κ) +
          ((m + 1 : ℕ) : ℝ) ^ (-κ) := by gcongr
      _ = _ := by field_simp; ring

/-- **Decreasing rearrangement.** For `e ≥ 0` on a finite set `U` there are numbers `t k ≥ 0` such
that at most `k` points have a value larger than `t k`, and the sum of the numbers `t ⌊w / 4⌋`
over `1 ≤ w ≤ #U` is at most `4 ∑ e`. -/
theorem exists_decreasing_bound {V : Type*} [DecidableEq V] (U : Finset V) (e : V → ℝ)
    (he : ∀ v, 0 ≤ e v) : ∃ t : ℕ → ℝ, (∀ k, 0 ≤ t k) ∧ (∀ k, #{v ∈ U | t k < e v} ≤ k) ∧
      ∑ w ∈ Icc 1 #U, t (w / 4) ≤ 4 * ∑ v ∈ U, e v := by
  obtain ⟨t, ht0, ht, hts⟩ : ∃ t : ℕ → ℝ, (∀ k, 0 ≤ t k) ∧ (∀ k, #{v ∈ U | t k < e v} ≤ k) ∧
      ∑ k ∈ range #U, t k = ∑ v ∈ U, e v := by
    induction U using Finset.induction_on_max_value e with
    | empty => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
    | insert a s ha hmax ih =>
      obtain ⟨t, ht0, ht, hts⟩ := ih
      refine ⟨fun k => Nat.casesOn k (e a) t, fun k => ?_, fun k => ?_, ?_⟩
      · cases k with
        | zero => exact he a
        | succ k => exact ht0 k
      · cases k with
        | zero =>
          refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv => not_lt.2 ?_)).le
          rcases mem_insert.1 hv with rfl | hv
          exacts [le_rfl, hmax v hv]
        | succ k =>
          refine (card_le_card (filter_insert (fun v => t k < e v) a s).subset).trans ?_
          split_ifs
          · exact (card_insert_le _ _).trans (Nat.succ_le_succ (ht k))
          · exact (ht k).trans k.le_succ
      · rw [card_insert_of_notMem ha, sum_range_succ', sum_insert ha, ← hts, add_comm]
        rfl
  refine ⟨t, ht0, ht, ?_⟩
  rw [← hts, mul_sum, ← sum_fiberwise_of_maps_to (s := Icc 1 #U) (t := range #U)
    (g := fun w => w / 4) fun w hw => by
      have := mem_Icc.1 hw
      exact mem_range.2 (by omega)]
  refine sum_le_sum fun k _ => ?_
  rw [sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2], sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (ht0 k)
  have h1 : #{w ∈ Icc 1 #U | w / 4 = k} ≤ #(Ico (4 * k) (4 * k + 4)) :=
    card_le_card fun w hw => by
      have := (mem_filter.1 hw).2
      exact mem_Ico.2 (by omega)
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h1
  exact_mod_cast h1

/-- Among any `w` sites of `U`, at least half have an exceptional probability `e v ≤ t ⌊w / 4⌋`
and satisfy `e v + p v ≤ 8 T / w`, if the sum of `e + p` over `U` is at most `2 T`. -/
theorem card_le_two_mul_card_good {V : Type*} [DecidableEq V] {U X : Finset V} (hX : X ⊆ U)
    {e p : V → ℝ} (he : ∀ v, 0 ≤ e v) (hp : ∀ v, 0 ≤ p v) {t : ℕ → ℝ}
    (ht : ∀ k, #{v ∈ U | t k < e v} ≤ k) {T : ℝ} (hT : 0 < T)
    (hsum : ∑ v ∈ U, (e v + p v) ≤ 2 * T) :
    #X ≤ 2 * #{v ∈ X | e v ≤ t (#X / 4) ∧ e v + p v ≤ 8 * T / #X} := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp
  have hX0 : (0 : ℝ) < #X := by exact_mod_cast hne.card_pos
  have h1 : 4 * #{v ∈ X | t (#X / 4) < e v} ≤ #X := by
    have := (card_le_card (filter_subset_filter (fun v => t (#X / 4) < e v) hX)).trans (ht _)
    omega
  have h2 : 4 * #{v ∈ X | 8 * T / #X < e v + p v} ≤ #X := by
    have h3 : #{v ∈ X | 8 * T / #X < e v + p v} * (8 * T / #X) ≤ 2 * T := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun v hv => (mem_filter.1 hv).2.le).trans (le_trans ?_ hsum)
      exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hX)
        fun v _ _ => add_nonneg (he v) (hp v)
    rw [mul_div_assoc', div_le_iff₀ hX0] at h3
    have h4 : (4 * #{v ∈ X | 8 * T / #X < e v + p v} : ℝ) ≤ #X := by nlinarith
    exact_mod_cast h4
  have h3 : #X ≤ #{v ∈ X | e v ≤ t (#X / 4) ∧ e v + p v ≤ 8 * T / #X} +
      (#{v ∈ X | t (#X / 4) < e v} + #{v ∈ X | 8 * T / #X < e v + p v}) := by
    refine le_trans (card_le_card fun v hv => ?_)
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    simp only [mem_union, mem_filter, hv, true_and]
    by_cases ha : e v ≤ t (#X / 4)
    · by_cases hb : e v + p v ≤ 8 * T / #X
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr (Or.inr (not_le.1 hb))
    · exact Or.inr (Or.inl (not_le.1 ha))
  omega

end TopComb.TolerantTverberg
