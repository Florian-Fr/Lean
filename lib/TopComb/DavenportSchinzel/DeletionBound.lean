module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.NumberTheory.Harmonic.Bounds
public import TopComb.Combinatorics.DeletionRecurrence
public import TopComb.DavenportSchinzel.Blocks

/-!
# The bound `2 n ln n + 3 n` for Davenport–Schinzel sequences of order `3`

If a letter `a` is deleted from a Davenport–Schinzel sequence of order `3`, then equal adjacent
letters can occur only at the places of the first and of the last `a`, since `b a b` between two
other occurrences of `a` is an alternation of length `5`. So the deletion of a letter that occurs
most rarely gives `λ_3(n) ≤ λ_3(n - 1) + λ_3(n) / n + 2`, and the solution of this recurrence is of
order `n log n`.

## Main results

* `TopComb.IsDavenportSchinzel.exists_erase`: deletion of all occurrences of a letter.
* `TopComb.DavenportSchinzel.sub_one_mul_maxLength_three_le`: the recurrence
  `(n - 1) λ_3(n) ≤ n (λ_3(n - 1) + 2)`.
* `TopComb.DavenportSchinzel.maxLength_three_le_log`: `λ_3(n) ≤ 2 n ln n + 3 n`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Proposition 7.1.1.
-/

@[expose] public section

open List

namespace TopComb

variable {α : Type*}

private theorem isChain_filter_ne [DecidableEq α] {a : α} {w : List α} (h : w.IsChain (· ≠ ·))
    (h' : ∀ b, b ≠ a → ¬ [b, a, b] <+ w) : (w.filter (· ≠ a)).IsChain (· ≠ ·) := by
  induction w with
  | nil => exact isChain_nil
  | cons c w ih =>
    have hw := ih (isChain_cons.1 h).2 fun b hb hs => h' b hb (hs.cons c)
    by_cases hc : c = a
    · rwa [filter_cons_of_neg (by simpa using hc)]
    rw [filter_cons_of_pos (by simpa using hc)]
    refine isChain_cons.2 ⟨fun y hy => ?_, hw⟩
    rintro rfl
    match w, h with
    | [], _ => simp at hy
    | d :: w, h =>
      have hcd := (isChain_cons_cons.1 h).1
      by_cases hd : d = a
      · subst hd
        rw [filter_cons_of_neg (by simp)] at hy
        have : c ∈ w := (mem_filter.1 (mem_of_mem_head? hy)).1
        exact h' c hc (((singleton_sublist.2 this).cons_cons d).cons_cons c)
      · rw [filter_cons_of_pos (by simpa using hd), head?_cons, Option.mem_some_iff] at hy
        exact hcd hy.symm

private theorem filter_ne_eq_self [DecidableEq α] {a : α} {w : List α} (h : a ∉ w) :
    w.filter (· ≠ a) = w :=
  filter_eq_self.2 fun b hb => by simpa using fun h' : b = a => h (h' ▸ hb)

open DavenportSchinzel

/-- **Deletion of a letter** from a Davenport–Schinzel sequence of order `3`: if all occurrences of
`a` and at most two more letters are deleted, then the remaining word is a Davenport–Schinzel
sequence of order `3`. -/
theorem IsDavenportSchinzel.exists_erase [DecidableEq α] {w : List α}
    (h : IsDavenportSchinzel 3 w) (a : α) :
    ∃ u, IsDavenportSchinzel 3 u ∧ u <+ w.filter (· ≠ a) ∧ w.length ≤ u.length + w.count a + 2 := by
  have hc := h.isChain
  -- the word is divided into at most three parts without `a` or in the interior
  have key : ∃ v : Fin 3 → List α, (∀ k, (v k).IsChain (· ≠ ·)) ∧
      (ofFn v).flatten = w.filter (· ≠ a) := by
    by_cases ha : a ∈ w
    · obtain ⟨x, y, rfl, hx⟩ := eq_append_cons_of_mem ha
      by_cases hy : a ∈ y
      · obtain ⟨t', z', hy', ht⟩ := eq_append_cons_of_mem (mem_reverse.2 hy)
        obtain ⟨t, rfl⟩ : ∃ t, t.reverse = t' := ⟨t'.reverse, reverse_reverse _⟩
        obtain ⟨z, rfl⟩ : ∃ z, z.reverse = z' := ⟨z'.reverse, reverse_reverse _⟩
        rw [mem_reverse] at ht
        obtain rfl : y = z ++ a :: t := by
          rw [← reverse_reverse y, hy']
          simp
        refine ⟨![x, z.filter (· ≠ a), t], fun k => ?_, ?_⟩
        · fin_cases k
          · exact hc.infix ⟨[], a :: (z ++ a :: t), by simp⟩
          · refine isChain_filter_ne (hc.infix ⟨x ++ [a], a :: t, by simp⟩) fun b hb hs => ?_
            refine h.not_sublist a b hb.symm ?_
            have h1 : [a] ++ ([b, a, b] ++ [a]) <+ x ++ a :: (z ++ a :: t) := by
              refine Sublist.trans ?_ (sublist_append_right _ _)
              exact (hs.append ((nil_sublist t).cons_cons a)).cons_cons a
            exact h1
          · exact hc.infix ⟨x ++ a :: (z ++ [a]), [], by simp⟩
        · rw [filter_append, filter_cons_of_neg (by simp), filter_append,
            filter_cons_of_neg (by simp), filter_ne_eq_self hx, filter_ne_eq_self ht]
          simp [ofFn_succ]
      · refine ⟨![x, y, []], fun k => ?_, ?_⟩
        · fin_cases k
          · exact hc.infix ⟨[], a :: y, by simp⟩
          · exact hc.infix ⟨x ++ [a], [], by simp⟩
          · exact isChain_nil
        · rw [filter_append, filter_cons_of_neg (by simp), filter_ne_eq_self hx,
            filter_ne_eq_self hy]
          simp [ofFn_succ]
    · refine ⟨![w, [], []], fun k => ?_, ?_⟩
      · fin_cases k
        exacts [hc, isChain_nil, isChain_nil]
      · rw [filter_ne_eq_self ha]
        simp [ofFn_succ]
  obtain ⟨v, hv, hvw⟩ := key
  obtain ⟨u, h1, h2, h3⟩ := exists_collapse v hv
  have h4 := hvw ▸ flatten_ofFn_sublist h1
  refine ⟨_, h.sublist (h4.trans filter_sublist) h2, h4, ?_⟩
  have h5 : w.length = (w.filter (· ≠ a)).length + w.count a := by
    rw [count_eq_countP, ← countP_eq_length_filter, add_comm,
      length_eq_countP_add_countP (· == a) (l := w)]
    congr 2
  rw [← length_flatten_ofFn, ← length_flatten_ofFn, hvw] at h3
  have h6 : ∑ k, min 1 (v k).length ≤ ∑ _k : Fin 3, 1 :=
    Finset.sum_le_sum fun k _ => Nat.min_le_left _ _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h6
  omega

namespace DavenportSchinzel

/-- **The recurrence** `(n - 1) λ_3(n) ≤ n (λ_3(n - 1) + 2)` for `n ≥ 1`: a letter that occurs most
rarely is deleted. -/
theorem sub_one_mul_maxLength_three_le {n : ℕ} (hn : 1 ≤ n) :
    (n - 1) * maxLength 3 n ≤ n * (maxLength 3 (n - 1) + 2) := by
  obtain ⟨w, hw, h⟩ := exists_length_eq_maxLength 3 n
  have h1 : ∃ a : Fin n, n * w.count a ≤ w.length := by
    by_contra hlt
    push Not at hlt
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h2 := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
      fun a _ => hlt a
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← Finset.sum_subset (Finset.subset_univ w.toFinset) (fun a _ ha => count_eq_zero.2
        (by simpa using ha)), sum_toFinset_count_eq_length] at h2
    exact lt_irrefl _ h2
  obtain ⟨a, ha⟩ := h1
  obtain ⟨u, h2, h3, h4⟩ := hw.exists_erase a
  have h5 : u.length ≤ maxLength 3 (n - 1) := by
    refine h2.length_le_maxLength (S := Finset.univ.erase a) (fun x hx => ?_) (by simp)
    simpa using (mem_filter.1 (h3.subset hx)).2
  rw [← h]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel] at h5 ⊢
  nlinarith

/-- **`λ_3(n) ≤ 2 n ln n + 3 n`.** -/
theorem maxLength_three_le_log (n : ℕ) :
    (maxLength 3 n : ℝ) ≤ 2 * n * Real.log n + 3 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 := div_choose_le_add_sum (k := 1) (f := fun m => (maxLength 3 m : ℝ)) (e := fun _ => 2)
    (fun m hm => by
      have h := sub_one_mul_maxLength_three_le hm.le
      have h' : (((m - 1) * maxLength 3 m : ℕ) : ℝ) ≤ ((m * (maxLength 3 (m - 1) + 2) : ℕ) : ℝ) :=
        Nat.cast_le.2 h
      push_cast [Nat.cast_sub hm.le] at h'
      simpa using h') hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h2 : ∑ m ∈ Finset.Ico 1 n, (2 : ℝ) / m.choose 1 = 2 * (harmonic (n - 1) : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range, harmonic]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.choose_one_right, div_eq_mul_inv]
    push_cast
    rw [add_comm]
  have h3 : (harmonic (n - 1) : ℝ) ≤ 1 + Real.log n := by
    refine (harmonic_le_one_add_log (n - 1)).trans (add_le_add_right ?_ _)
    rcases Nat.eq_zero_or_pos (n - 1) with h | h
    · rw [h]
      simpa using Real.log_natCast_nonneg n
    · exact Real.log_le_log (Nat.cast_pos.2 h) (Nat.cast_le.2 (Nat.sub_le n 1))
  rw [h2] at h1
  simp only [Nat.choose_one_right, maxLength_one_right, Nat.cast_one] at h1
  rw [div_le_iff₀ hn0] at h1
  nlinarith [mul_le_mul_of_nonneg_right h3 hn0.le]

end DavenportSchinzel

end TopComb
