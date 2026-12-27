module

public import Mathlib.Analysis.Asymptotics.Theta
public import TopComb.DavenportSchinzel.InverseAckermannBound
public import TopComb.DavenportSchinzel.SuperlinearLength

/-!
# Chapter 7: Davenport–Schinzel sequences of superlinear length

J. Matoušek, *Lectures on Discrete Geometry*, Sections 7.2 and 7.3, pp. 169–174. The number `λ_3(n)`
is `maxLength 3 n`. The construction of Theorem 7.2.1 is carried out for words instead of segments,
as in Exercise 7.2.1: the number `f_k(m)` of the fans is `fanCount k m`, and the word that
corresponds to the lower envelope is `(fanWord k m).map FanToken.read`.
-/

public section

open Filter Asymptotics TopComb TopComb.DavenportSchinzel

namespace LecturesOnDiscreteGeometry

/-- **The construction for sequences** (pp. 170–172, Exercise 7.2.1). The word for `k` and `m ≥ 1`
is a Davenport–Schinzel sequence of order `3`. Its letters are the pairs `(F, i)` with `F < f_k(m)`
and `i < m`, for the segment `i` of the fan `F`, so that their number is `m f_k(m)`. -/
theorem page_170_construction (k m : ℕ) (hm : 1 ≤ m) :
    IsDavenportSchinzel 3 ((fanWord k m).map FanToken.read) ∧
    (∀ F i, (F, i) ∈ (fanWord k m).map FanToken.read ↔ F < fanCount k m ∧ i < m) ∧
    ((fanWord k m).map FanToken.read).toFinset.card = m * fanCount k m := by
  refine ⟨isDavenportSchinzel_fanWord k hm, fun F i => mem_map_read_fanWord_iff k hm, ?_⟩
  have h : ((fanWord k m).map FanToken.read).toFinset =
      Finset.range (fanCount k m) ×ˢ Finset.range m := by
    ext x
    rw [List.mem_toFinset, mem_map_read_fanWord_iff k hm, Finset.mem_product, Finset.mem_range,
      Finset.mem_range]
  rw [h, Finset.card_product, Finset.card_range, Finset.card_range, mul_comm]

/-- **The recursion** (p. 172). The numbers of fans satisfy `f_1(m) = 1`, `f_k(1) = 2 f_{k-1}(2)`
and `f_k(m) = f_{k-1}(M) M` with `M = f_k(m-1)`, for `k, m ≥ 2`. The lengths `e_k(m)` of the words
satisfy `e_1(m) = m`, `e_k(1) = e_{k-1}(2) + 2 f_{k-1}(2)` and
`e_k(m) = e_{k-1}(M) + f_{k-1}(M) (e_k(m-1) + M - 1)`. Consequently `e_k(m) ≥ k m f_k(m) / 2`. -/
theorem page_172_recursion :
    (∀ m, fanCount 1 m = 1) ∧
    (∀ k, 2 ≤ k → fanCount k 1 = 2 * fanCount (k - 1) 2) ∧
    (∀ k m, 2 ≤ k → 2 ≤ m →
      fanCount k m = fanCount (k - 1) (fanCount k (m - 1)) * fanCount k (m - 1)) ∧
    (∀ m, 1 ≤ m → (fanWord 1 m).length = m) ∧
    (∀ k, 2 ≤ k → (fanWord k 1).length = (fanWord (k - 1) 2).length + 2 * fanCount (k - 1) 2) ∧
    (∀ k m, 2 ≤ k → 2 ≤ m → (fanWord k m).length =
      (fanWord (k - 1) (fanCount k (m - 1))).length + fanCount (k - 1) (fanCount k (m - 1)) *
        ((fanWord k (m - 1)).length + fanCount k (m - 1) - 1)) ∧
    ∀ k m, 1 ≤ m → (k * m * fanCount k m : ℝ) / 2 ≤ (fanWord k m).length := by
  refine ⟨fanCount_one, fun k hk => ?_, fun k m hk hm => ?_, fun _ => length_fanWord_one,
    fun k hk => ?_, fun k m hk hm => ?_, fun k m hm => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [fanCount_add_two_one, mul_comm]
    rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact fanCount_add_two_succ k (m + 1)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [length_fanWord_add_two_one, mul_comm 2]
    rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [length_fanWord_add_two]
    have : 1 ≤ fanCount (k + 2) (m + 1) := fanCount_pos _ _
    rw [← Nat.add_sub_assoc this]
    rfl
  · have h : (k * m * fanCount k m : ℝ) ≤ 2 * (fanWord k m).length := by
      exact_mod_cast mul_fanCount_le_two_mul_length k hm
    linarith

/-- **Theorem 7.2.1 for sequences** (p. 169). The number `λ_3(n)` is superlinear: for every `C`
there is `n ≥ 1` with `λ_3(n) ≥ C n`. Indeed `λ_3(n) / n` tends to infinity. -/
theorem theorem_7_2_1_sequences :
    (∀ C : ℝ, ∃ n : ℕ, 1 ≤ n ∧ C * n ≤ maxLength 3 n) ∧
    Tendsto (fun n : ℕ => (maxLength 3 n : ℝ) / n) atTop atTop := by
  refine ⟨fun C => ?_, tendsto_maxLength_three_div⟩
  obtain ⟨n, h1, h2⟩ := ((tendsto_maxLength_three_div.eventually_ge_atTop C).and
    (eventually_ge_atTop 1)).exists
  exact ⟨n, h2, (le_div_iff₀ (by exact_mod_cast h2)).1 h1⟩

/-- **The lower bound with the inverse Ackermann function** (p. 174). For every `n` one has
`λ_3(n) ≥ n α(n) / 2 - 2 n`. Hence `λ_3(n) = Ω(n α(n))`. -/
theorem page_174_lower_bound :
    (∀ n : ℕ, (n : ℝ) * inverseAckermann n / 2 - 2 * n ≤ maxLength 3 n) ∧
    (fun n : ℕ => (n : ℝ) * inverseAckermann n) =O[atTop] fun n : ℕ => (maxLength 3 n : ℝ) := by
  constructor
  · intro n
    have h : (n : ℝ) * inverseAckermann n ≤ 2 * maxLength 3 n + 4 * n := by
      exact_mod_cast mul_inverseAckermann_le_maxLength_three n
    linarith
  · refine IsBigO.of_bound 6 (Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast mul_inverseAckermann_le_six_mul_maxLength_three n

/-- **The order of magnitude of `λ_3(n)`** (pp. 173–174): `λ_3(n) = Θ(n α(n))`. More precisely
`n α(n) / 6 ≤ λ_3(n) ≤ 70 n α(n)` for every `n`. -/
theorem page_174_order_of_magnitude :
    (fun n : ℕ => (maxLength 3 n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ) * inverseAckermann n) ∧
    ∀ n, n * inverseAckermann n ≤ 6 * maxLength 3 n ∧
      maxLength 3 n ≤ 70 * n * inverseAckermann n := by
  refine ⟨⟨IsBigO.of_bound 70 (Eventually.of_forall fun n => ?_), page_174_lower_bound.2⟩, fun n =>
    ⟨mul_inverseAckermann_le_six_mul_maxLength_three n, maxLength_three_le_inverseAckermann n⟩⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact_mod_cast maxLength_three_le_inverseAckermann n

end LecturesOnDiscreteGeometry
