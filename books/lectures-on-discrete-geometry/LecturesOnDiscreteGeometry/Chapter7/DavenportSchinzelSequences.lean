module

public import TopComb.DavenportSchinzel.DeletionBound
public import TopComb.DavenportSchinzel.LogarithmicBounds

/-!
# Chapter 7: Davenport–Schinzel sequences

J. Matoušek, *Lectures on Discrete Geometry*, Section 7.1, pp. 166–168, and Section 7.4,
pp. 181–182. The number `λ_s(n)` is `maxLength s n`, and the number `ψ_s^t(m, n)` of Exercise 7.4.1
is `maxBlockLength s t m n`; in particular, `ψ_s(m, n)` is `maxBlockLength s 1 m n`.
-/

public section

open Finset TopComb TopComb.DavenportSchinzel

namespace LecturesOnDiscreteGeometry

/-- **Davenport–Schinzel sequences** (p. 166). The sequence `a_1, …, a_ℓ` of symbols from
`1, …, n` is a Davenport–Schinzel sequence of order `s` if and only if adjacent terms are different
and there are no symbols `a ≠ b` and indices `i_1 < … < i_{s+2}` such that the terms with these
indices are `a, b, a, b, …`. -/
theorem page_166_davenport_schinzel (s : ℕ) {n ℓ : ℕ} (a : Fin ℓ → Fin n) :
    IsDavenportSchinzel s (List.ofFn a) ↔
      (∀ (i : ℕ) (hi : i + 1 < ℓ), a ⟨i, by omega⟩ ≠ a ⟨i + 1, hi⟩) ∧
      ¬ ∃ (b c : Fin n) (i : Fin (s + 2) → Fin ℓ), b ≠ c ∧ StrictMono i ∧
        ∀ k, a (i k) = if Even (k : ℕ) then b else c := by
  have key : ∀ b c : Fin n, List.Sublist (alternating b c (s + 2)) (List.ofFn a) ↔
      ∃ i : Fin (s + 2) → Fin ℓ, StrictMono i ∧ ∀ k, a (i k) = if Even (k : ℕ) then b else c := by
    intro b c
    rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨fun k => Fin.cast (List.length_ofFn) (f (Fin.cast (length_alternating b c _).symm k)),
        fun k l h => f.strictMono h, fun k => ?_⟩
      have := hf (Fin.cast (length_alternating b c _).symm k)
      simp only [List.get_eq_getElem, getElem_alternating, List.getElem_ofFn] at this
      exact this.symm
    · rintro ⟨i, hi, h⟩
      refine ⟨OrderEmbedding.ofStrictMono (fun k => Fin.cast (List.length_ofFn).symm
        (i (Fin.cast (length_alternating b c _) k))) fun k l hkl => hi hkl, fun k => ?_⟩
      have := h (Fin.cast (length_alternating b c _) k)
      simp only [List.get_eq_getElem, getElem_alternating, List.getElem_ofFn]
      exact this.symm
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have := List.isChain_iff_getElem.1 h.isChain i (by simpa using hi)
      simpa using this
    · rintro ⟨b, c, i, hbc, hi⟩
      exact h.not_sublist b c hbc ((key b c).2 ⟨i, hi⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨List.isChain_iff_getElem.2 fun i hi => ?_, fun b c hbc h => ?_⟩
    · simpa using h1 i (by simpa using hi)
    · obtain ⟨i, hi⟩ := (key b c).1 h
      exact h2 ⟨b, c, i, hbc, hi⟩

/-- **The numbers `λ_s(n)`** (p. 167 and Exercise 7.1.3). The largest length `λ_s(n)` of a
Davenport–Schinzel sequence of order `s` over `n` symbols exists, and it is at most
`1 + s C(n, 2)`. The symbols may belong to any set with `n` elements. -/
theorem page_167_finite (s n : ℕ) :
    IsGreatest {ℓ | ∃ w : List (Fin n), IsDavenportSchinzel s w ∧ w.length = ℓ} (maxLength s n) ∧
    maxLength s n ≤ 1 + s * n.choose 2 ∧
    ∀ (α : Type) (S : Finset α), S.card = n → ∀ w : List α, IsDavenportSchinzel s w →
      (∀ x ∈ w, x ∈ S) → w.length ≤ maxLength s n := by
  refine ⟨⟨exists_length_eq_maxLength s n, ?_⟩, maxLength_le_choose s n,
    fun α S hS w hw h => hw.length_le_maxLength h hS.le⟩
  rintro _ ⟨w, hw, rfl⟩
  simpa using hw.length_le_maxLength_card

/-- **Monotonicity of `λ_s(n)`** (p. 167). The number `λ_s(n)` is monotone in `n` and in `s`, and
`λ_s(m) + λ_s(n) ≤ λ_s(m + n)` for `s ≥ 1`. -/
theorem page_167_monotone (s : ℕ) :
    Monotone (maxLength s) ∧ (∀ n, maxLength s n ≤ maxLength (s + 1) n) ∧
    (1 ≤ s → ∀ m n, maxLength s m + maxLength s n ≤ maxLength s (m + n)) :=
  ⟨maxLength_mono s, maxLength_mono_order s.le_succ, maxLength_add_le⟩

/-- **The orders `1` and `2`** (p. 167 and Exercise 7.1.2): `λ_1(n) = n`, and `λ_2(n) = 2 n - 1` for
`n ≥ 1`. -/
theorem page_167_orders_one_two (n : ℕ) :
    maxLength 1 n = n ∧ (1 ≤ n → maxLength 2 n = 2 * n - 1) :=
  ⟨maxLength_one n, maxLength_two⟩

/-- **Exercise 7.4.1 (a)** (p. 181): `λ_s(n) = ψ_s^{s-1}(n, n)` for `s ≥ 2`. Here `ψ_s^t(m, n)` is
the largest length of a Davenport–Schinzel sequence of order `s` over `n` symbols that is the
concatenation of at most `m` Davenport–Schinzel sequences of order `t`. -/
theorem exercise_7_4_1_a {s : ℕ} (hs : 2 ≤ s) (n : ℕ) :
    IsGreatest {ℓ | ∃ w : List (Fin n), IsDavenportSchinzel s w ∧
      (∃ L : List (List (Fin n)), L.length ≤ n ∧ (∀ l ∈ L, IsDavenportSchinzel (s - 1) l) ∧
        L.flatten = w) ∧ w.length = ℓ} (maxBlockLength s (s - 1) n n) ∧
    maxLength s n = maxBlockLength s (s - 1) n n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hs)
  refine ⟨⟨exists_length_eq_maxBlockLength _ _ _ _, ?_⟩, maxLength_succ_eq_maxBlockLength t n⟩
  rintro _ ⟨w, hw, hb, rfl⟩
  exact hw.length_le_maxBlockLength hb (S := univ) (by simp) (by simp)

/-- **Exercise 7.4.1 (c)** (p. 182), for the order `s + 2`. Let `m = m_1 + ⋯ + m_p`. Then there are
numbers `a_k` (local symbols), `b_k` (starting symbols), `c_k` (ending symbols) and `N` (symbols in
at least two parts) with `∑ a_k + N ≤ n`, `∑ b_k ≤ N` and `∑ c_k ≤ N` such that
`ψ_{s+2}(m, n) ≤ 4 m + ∑ ψ_{s+2}(m_k, a_k) + ∑ ψ_{s+1}(m_k, b_k) + ∑ ψ_{s+1}(m_k, c_k) + M`, where
`M = 0` for `p ≤ 2` and `M = ψ_{s+2}^s(p, N)` for `p > 2`. -/
theorem exercise_7_4_1_c (s n p : ℕ) (m : Fin p → ℕ) :
    ∃ (a b c : Fin p → ℕ) (N : ℕ), ∑ k, a k + N ≤ n ∧ ∑ k, b k ≤ N ∧ ∑ k, c k ≤ N ∧
      maxBlockLength (s + 2) 1 (∑ k, m k) n ≤ 4 * ∑ k, m k +
        ∑ k, maxBlockLength (s + 2) 1 (m k) (a k) + ∑ k, maxBlockLength (s + 1) 1 (m k) (b k) +
        ∑ k, maxBlockLength (s + 1) 1 (m k) (c k) +
        if p ≤ 2 then 0 else maxBlockLength (s + 2) s p N :=
  maxBlockLength_recurrence s n m

/-- **Exercise 7.4.1 (d)** (p. 182). For every `s ≥ 2` there is a constant `C` such that
`ψ_s(m, n) ≤ C (m + n) log^{s-2}(m + 1)` and `λ_s(n) ≤ C n log^{s-2}(n + 1)` for all `m` and `n`. -/
theorem exercise_7_4_1_d {s : ℕ} (hs : 2 ≤ s) : ∃ C : ℝ,
    (∀ m n : ℕ, (maxBlockLength s 1 m n : ℝ) ≤ C * (m + n) * Real.log (m + 1) ^ (s - 2)) ∧
    ∀ n : ℕ, (maxLength s n : ℝ) ≤ C * n * Real.log (n + 1) ^ (s - 2) := by
  obtain ⟨C, -, h⟩ := exists_maxBlockLength_le_mul_log_pow hs
  obtain ⟨D, -, h'⟩ := exists_maxLength_le_mul_log_pow hs
  refine ⟨max C D, fun m n => (h m n).trans ?_, fun n => (h' n).trans ?_⟩
  · have := Real.log_nonneg (show (1 : ℝ) ≤ m + 1 by linarith [m.cast_nonneg (α := ℝ)])
    gcongr
    exact le_max_left _ _
  · have := Real.log_nonneg (show (1 : ℝ) ≤ n + 1 by linarith [n.cast_nonneg (α := ℝ)])
    gcongr
    exact le_max_right _ _

end LecturesOnDiscreteGeometry
