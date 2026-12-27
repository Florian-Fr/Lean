module

public import Mathlib.Data.Nat.Log
public import TopComb.Combinatorics.InverseAckermann
public import TopComb.DavenportSchinzel.Recurrence

/-!
# The upper bound `O(n α(n))` for Davenport–Schinzel sequences of order `3`

A Davenport–Schinzel sequence of order `3` with `n ≥ 1` letters is divided into the maximal factors
that decrease with respect to the order of the first occurrences of the letters. If two such factors
meet at the adjacent letters `a, b`, then this is the last occurrence of `a` or the first occurrence
of `b`, and hence there are at most `2 n - 1` factors. Thus `λ_3(n) = ψ_3(2 n, n)`.

The recurrence for `ψ_3(m, n)` is solved by a double induction: `ψ_3(m, n) ≤ (4 k - 4) r m +
(4 k - 2) n` for all powers `m` of `2` with `m ≤ A_k(r)`, where `A_k` is the Ackermann hierarchy and
`k ≥ 2`. If `m` exceeds `q = A_k(r-1)`, then the recurrence is used with `m / q` parts of size `q`,
and the bound for `k - 1` applies to `ψ_3(m / q, N)`, since `m / q ≤ A_k(r) = A_{k-1}(q)`. For
`k = α(n) + 1` and `r = 4` this gives `λ_3(n) = O(n α(n))`.

## Main results

* `TopComb.IsDavenportSchinzel.hasBlocks_one`: a sequence of order `3` with `n` letters is the
  concatenation of at most `2 n - 1` words without repeated letters.
* `TopComb.DavenportSchinzel.maxLength_three_eq_maxBlockLength`: `λ_3(n) = ψ_3(2 n, n)`.
* `TopComb.DavenportSchinzel.maxBlockLength_three_two_pow_le`: `ψ_3(2^j, n) ≤ 4 j 2^j + 6 n`.
* `TopComb.DavenportSchinzel.maxBlockLength_three_ackermannHierarchy_le`: the bound for
  `m = A_k(r)`.
* `TopComb.DavenportSchinzel.maxBlockLength_three_le_inverseAckermann`:
  `ψ_3(m, n) ≤ 32 α(m) m + 6 α(m) n`.
* `TopComb.DavenportSchinzel.maxLength_three_le_inverseAckermann`: `λ_3(n) ≤ 70 n α(n)`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.4.
-/

@[expose] public section

open List

namespace TopComb

variable {α : Type*}

/-! ### Decomposition into words without repeated letters -/

/-- The part `x :: v` of a sequence `u ++ x :: v` of order `3` is the concatenation of words that
decrease with respect to the first occurrence in the sequence. Their number is at most the number of
the letters that occur for the first time after `x`, plus the number of the letters of `x :: v`. -/
private theorem exists_decreasing_blocks [DecidableEq α] {w : List α}
    (h : IsDavenportSchinzel 3 w) (v : List α) : ∀ (u : List α) (x : α), u ++ x :: v = w →
      ∃ (l : List α) (L : List (List α)), ((x :: l) :: L).flatten = x :: v ∧
        (∀ l' ∈ (x :: l) :: L, l'.Pairwise fun a b => w.idxOf b < w.idxOf a) ∧
        L.length + 1 ≤ (w.toFinset \ (u ++ [x]).toFinset).card + (x :: v).toFinset.card := by
  induction v with
  | nil =>
    intro u x _
    exact ⟨[], [], by simp, by simp, by simp⟩
  | cons y v ih =>
    intro u x hw
    obtain ⟨l, L, h1, h2, h3⟩ := ih (u ++ [x]) y (by simpa using hw)
    have hxy : x ≠ y := by
      have := h.isChain
      rw [← hw] at this
      exact (isChain_cons_cons.1 (isChain_append.1 this).2.1).1
    have h4 : (w.toFinset \ (u ++ [x] ++ [y]).toFinset).card ≤
        (w.toFinset \ (u ++ [x]).toFinset).card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff le_rfl fun a ha => by
        simp only [mem_toFinset, mem_append] at ha ⊢
        exact Or.inl ha)
    have h5 : (y :: v).toFinset.card ≤ (x :: y :: v).toFinset.card :=
      Finset.card_le_card fun a ha => by
        rw [mem_toFinset] at ha ⊢
        exact mem_cons_of_mem _ ha
    by_cases hlt : w.idxOf y < w.idxOf x
    · -- the first block is extended
      refine ⟨y :: l, L, by simpa using h1, ?_, by omega⟩
      intro l' hl'
      rcases mem_cons.1 hl' with rfl | hl'
      · have h6 := h2 _ mem_cons_self
        refine pairwise_cons.2 ⟨fun z hz => ?_, h6⟩
        rcases mem_cons.1 hz with rfl | hz
        · exact hlt
        · exact ((pairwise_cons.1 h6).1 z hz).trans hlt
      · exact h2 l' (mem_cons_of_mem _ hl')
    · -- a block begins at `y`
      refine ⟨[], (y :: l) :: L, by simpa using h1, ?_, ?_⟩
      · intro l' hl'
        rcases mem_cons.1 hl' with rfl | hl'
        · exact pairwise_singleton _ _
        · exact h2 l' hl'
      rw [length_cons]
      by_cases hx : x ∈ y :: v
      · by_cases hy : y ∈ u ++ [x]
        · exfalso
          have hyu : y ∈ u := by simpa [hxy.symm] using hy
          have hxv : x ∈ v := (mem_cons.1 hx).resolve_left hxy
          have h6 : w.idxOf x < u.idxOf y := by
            have h7 : w.idxOf y = u.idxOf y := by rw [← hw, idxOf_append_of_mem hyu]
            have h8 : w.idxOf x ≠ w.idxOf y := fun h9 => hxy ((idxOf_inj (by
              rw [← hw]
              simp)).1 h9)
            omega
          -- the first occurrence of `x` precedes that of `y`
          obtain ⟨u₁, u₂, hu, hu'⟩ := eq_append_cons_of_mem hyu
          have h9 : u.idxOf y = u₁.length := by
            rw [hu, idxOf_append_of_notMem hu']
            simp
          have hxu : x ∈ u₁ := by
            by_contra hx1
            have h10 : w.idxOf x = u₁.length + (y :: u₂ ++ x :: y :: v).idxOf x := by
              rw [← hw, hu, append_assoc, idxOf_append_of_notMem hx1]
            omega
          refine h.not_sublist x y hxy ?_
          simp only [DavenportSchinzel.alternating_succ, DavenportSchinzel.alternating_zero]
          rw [← hw, hu, append_assoc]
          have h11 : [x, y, x] <+ x :: y :: v :=
            ((singleton_sublist.2 hxv).cons_cons y).cons_cons x
          exact (singleton_sublist.2 hxu).append
            ((h11.trans (sublist_append_right u₂ _)).cons_cons y)
        · have h6 : (w.toFinset \ (u ++ [x] ++ [y]).toFinset).card <
              (w.toFinset \ (u ++ [x]).toFinset).card := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
              ⟨Finset.sdiff_subset_sdiff le_rfl fun a ha => ?_, fun h7 => ?_⟩)
            · simp only [mem_toFinset, mem_append] at ha ⊢
              exact Or.inl ha
            · have h8 : y ∈ w.toFinset \ (u ++ [x]).toFinset := by
                rw [Finset.mem_sdiff, mem_toFinset, mem_toFinset]
                exact ⟨by rw [← hw]; simp, hy⟩
              rw [← h7, Finset.mem_sdiff, mem_toFinset] at h8
              exact h8.2 (by simp)
          omega
      · have h6 : (x :: y :: v).toFinset.card = (y :: v).toFinset.card + 1 := by
          rw [toFinset_cons, Finset.card_insert_of_notMem (by rwa [mem_toFinset])]
        omega

/-- **A Davenport–Schinzel sequence of order `3` with `n` letters is the concatenation of at most
`2 n - 1` words without repeated letters.** Lemma 7.4.1 of J. Matoušek, *Lectures on Discrete
Geometry*. -/
theorem IsDavenportSchinzel.hasBlocks_one [DecidableEq α] {w : List α}
    (h : IsDavenportSchinzel 3 w) :
    DavenportSchinzel.HasBlocks 1 (2 * w.toFinset.card - 1) w := by
  cases w with
  | nil => exact DavenportSchinzel.hasBlocks_one_iff.2 ⟨[], by simp⟩
  | cons x v =>
    obtain ⟨l, L, h1, h2, h3⟩ := exists_decreasing_blocks h v [] x rfl
    refine DavenportSchinzel.hasBlocks_one_iff.2 ⟨_, ?_, fun l' hl' => ?_, h1⟩
    · have h4 : ((x :: v).toFinset \ ([] ++ [x]).toFinset).card + 1 = (x :: v).toFinset.card := by
        rw [nil_append, toFinset_cons (l := []), toFinset_nil, insert_empty_eq,
          Finset.sdiff_singleton_eq_erase, Finset.card_erase_add_one (by simp)]
      rw [length_cons]
      omega
    · refine (h2 l' hl').imp fun {a b} hab => ?_
      rintro rfl
      exact hab.false

namespace DavenportSchinzel

variable {j k m n r : ℕ}

/-- `λ_3(n) = ψ_3(2 n - 1, n)`. -/
theorem maxLength_three_eq_maxBlockLength_sub_one (n : ℕ) :
    maxLength 3 n = maxBlockLength 3 1 (2 * n - 1) n := by
  refine le_antisymm ?_ (maxBlockLength_le_maxLength _ _ _ _)
  obtain ⟨w, hw, h⟩ := exists_length_eq_maxLength 3 n
  rw [← h]
  have h1 : w.toFinset.card ≤ n := by simpa using Finset.card_le_univ w.toFinset
  exact hw.length_le_maxBlockLength (hw.hasBlocks_one.mono (by omega)) (S := Finset.univ)
    (fun x _ => Finset.mem_univ x) (by simp)

/-- `λ_3(n) = ψ_3(2 n, n)`. -/
theorem maxLength_three_eq_maxBlockLength (n : ℕ) :
    maxLength 3 n = maxBlockLength 3 1 (2 * n) n :=
  le_antisymm ((maxLength_three_eq_maxBlockLength_sub_one n).trans_le
    (maxBlockLength_mono 3 1 (Nat.sub_le _ _) le_rfl)) (maxBlockLength_le_maxLength _ _ _ _)

/-! ### Solution of the recurrence -/

/-- The recurrence for `p` parts with the same number `q` of blocks: a bound
`ψ_3(q, a) ≤ C + D a` for the parts and a bound `ψ_3(p, N) ≤ E + F N` with `F + 4 ≤ D`. -/
private theorem maxBlockLength_three_mul_le {p q C D E F : ℕ}
    (h1 : ∀ a, maxBlockLength 3 1 q a ≤ C + D * a) (h2 : ∀ a, maxBlockLength 3 1 p a ≤ E + F * a)
    (h3 : F + 4 ≤ D) (n : ℕ) :
    maxBlockLength 3 1 (p * q) n ≤ 4 * (p * q) + E + p * C + D * n := by
  obtain ⟨a, N, hn, h⟩ := maxBlockLength_three_recurrence n (fun _ : Fin p => q)
  have h4 : ∑ _k : Fin p, q = p * q := by simp
  rw [h4] at h
  have h5 : ∑ k, maxBlockLength 3 1 q (a k) ≤ p * C + D * ∑ k, a k := by
    refine (Finset.sum_le_sum fun k _ => h1 (a k)).trans ?_
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    simp
  have h6 : 4 * N + F * N ≤ D * N := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have h7 : D * n = D * ∑ k, a k + D * N := by rw [← hn, mul_add]
  have := h2 N
  omega

/-- **`ψ_3(m, n) ≤ 4 m log₂ m + 6 n` for powers `m` of `2`.** Section 7.4 of J. Matoušek, *Lectures
on Discrete Geometry*. -/
theorem maxBlockLength_three_two_pow_le (j n : ℕ) :
    maxBlockLength 3 1 (2 ^ j) n ≤ 4 * j * 2 ^ j + 6 * n := by
  induction j generalizing n with
  | zero =>
    have := maxBlockLength_one_le_mul 3 (2 ^ 0) n
    omega
  | succ j ih =>
    have h := maxBlockLength_three_mul_le (p := 2) (E := 0) (F := 2) ih
      (fun a => by simpa using maxBlockLength_one_le_mul 3 2 a) (by omega) n
    rw [pow_succ']
    refine h.trans (le_of_eq ?_)
    ring

/-- The bound for all powers `m` of `2` with `m ≤ A_k(r)`, where `k` is replaced by `k + 2`. -/
private theorem maxBlockLength_three_two_pow_le_of_le (k r : ℕ) :
    ∀ j n, 2 ^ j ≤ ackermannHierarchy (k + 2) r →
      maxBlockLength 3 1 (2 ^ j) n ≤ 4 * (k + 1) * r * 2 ^ j + (4 * k + 6) * n := by
  induction k generalizing r with
  | zero =>
    intro j n h
    rw [ackermannHierarchy_two, Nat.pow_le_pow_iff_right (by omega)] at h
    refine (maxBlockLength_three_two_pow_le j n).trans ?_
    have := Nat.mul_le_mul_right (2 ^ j) (Nat.mul_le_mul_left 4 h)
    simpa using this
  | succ k ihk =>
    induction r with
    | zero =>
      intro j n h
      rw [ackermannHierarchy_succ_zero (by omega)] at h
      have h1 := maxBlockLength_mono 3 1 h (le_refl n)
      have h2 := maxBlockLength_one_le_mul 3 1 n
      nlinarith
    | succ r ihr =>
      intro j n h
      rcases le_or_gt (2 ^ j) (ackermannHierarchy (k + 1 + 2) r) with h1 | h1
      · refine (ihr j n h1).trans ?_
        gcongr
        omega
      · obtain ⟨i, hi⟩ := exists_ackermannHierarchy_eq_two_pow (k := k + 1 + 2) (by omega) r
        rw [ackermannHierarchy_succ_succ (by omega), hi] at h
        rw [hi, Nat.pow_lt_pow_iff_right (by omega)] at h1
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h1.le
        have h2 : 2 ^ d ≤ ackermannHierarchy (k + 2) (2 ^ i) :=
          (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d i)).trans h
        have h3 := maxBlockLength_three_mul_le (fun a => ihr i a hi.ge)
          (fun a => ihk (2 ^ i) d a h2) (by omega) n
        rw [pow_add]
        refine h3.trans (le_of_eq ?_)
        ring

/-- **`ψ_3(m, n) ≤ (4 k - 4) r m + (4 k - 2) n`** for `k ≥ 2` and every power `m` of `2` with
`m ≤ A_k(r)`. -/
theorem maxBlockLength_three_two_pow_le_ackermannHierarchy (hk : 2 ≤ k)
    (h : 2 ^ j ≤ ackermannHierarchy k r) (n : ℕ) :
    maxBlockLength 3 1 (2 ^ j) n ≤ (4 * k - 4) * r * 2 ^ j + (4 * k - 2) * n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 := maxBlockLength_three_two_pow_le_of_le k r j n h
  rwa [show 4 * (k + 2) - 4 = 4 * (k + 1) by omega, show 4 * (k + 2) - 2 = 4 * k + 6 by omega]

/-- **`ψ_3(m, n) ≤ (4 k - 4) r m + (4 k - 2) n` for `m = A_k(r)`** and `k ≥ 2`. Section 7.4 of
J. Matoušek, *Lectures on Discrete Geometry*. -/
theorem maxBlockLength_three_ackermannHierarchy_le (hk : 2 ≤ k) (r n : ℕ) :
    maxBlockLength 3 1 (ackermannHierarchy k r) n ≤
      (4 * k - 4) * r * ackermannHierarchy k r + (4 * k - 2) * n := by
  obtain ⟨j, hj⟩ := exists_ackermannHierarchy_eq_two_pow hk r
  have h := maxBlockLength_three_two_pow_le_ackermannHierarchy hk hj.ge n
  rwa [← hj] at h

/-- `ψ_3(m, n) ≤ 2 (4 k - 4) r m + (4 k - 2) n` for `k ≥ 2` and every `m ≤ A_k(r)`. -/
theorem maxBlockLength_three_le_of_le_ackermannHierarchy (hk : 2 ≤ k)
    (h : m ≤ ackermannHierarchy k r) (n : ℕ) :
    maxBlockLength 3 1 m n ≤ 2 * (4 * k - 4) * r * m + (4 * k - 2) * n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := maxBlockLength_one_le_mul 3 0 n
    omega
  obtain ⟨i, hi⟩ := exists_ackermannHierarchy_eq_two_pow hk r
  have h1 : 2 ^ Nat.clog 2 m ≤ ackermannHierarchy k r := by
    rw [hi] at h ⊢
    exact Nat.pow_le_pow_right (by omega) (Nat.clog_le_of_le_pow h)
  have h2 : 2 ^ Nat.clog 2 m ≤ 2 * m := by
    rcases Nat.lt_or_ge m 2 with h3 | h3
    · obtain rfl : m = 1 := by omega
      simp
    · have h4 := Nat.pow_pred_clog_lt_self (b := 2) (x := m) (by omega)
      have h5 := Nat.clog_pos (b := 2) (by omega) h3
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' h5
      rw [hc] at h4 ⊢
      rw [pow_succ]
      simp only [Nat.pred_eq_sub_one, Nat.add_sub_cancel] at h4 ⊢
      omega
  calc maxBlockLength 3 1 m n ≤ maxBlockLength 3 1 (2 ^ Nat.clog 2 m) n :=
        maxBlockLength_mono 3 1 (Nat.le_pow_clog (by omega) m) le_rfl
    _ ≤ (4 * k - 4) * r * 2 ^ Nat.clog 2 m + (4 * k - 2) * n :=
        maxBlockLength_three_two_pow_le_ackermannHierarchy hk h1 n
    _ ≤ (4 * k - 4) * r * (2 * m) + (4 * k - 2) * n := by gcongr
    _ = _ := by ring

/-- **`ψ_3(m, n) = O((m + n) α(m))`**: more precisely `ψ_3(m, n) ≤ 32 α(m) m + 6 α(m) n`. -/
theorem maxBlockLength_three_le_inverseAckermann (m n : ℕ) :
    maxBlockLength 3 1 m n ≤ 32 * inverseAckermann m * m + 6 * inverseAckermann m * n := by
  have h0 := one_le_inverseAckermann m
  have h1 := two_mul_le_ackermannHierarchy_inverseAckermann m
  have h2 := maxBlockLength_three_le_of_le_ackermannHierarchy (k := inverseAckermann m + 1)
    (r := 4) (m := m) (by omega) (by omega) n
  refine h2.trans (Nat.add_le_add (le_of_eq ?_) (Nat.mul_le_mul_right _ (by omega)))
  rw [show 4 * (inverseAckermann m + 1) - 4 = 4 * inverseAckermann m by omega]
  ring

/-- `λ_3(n) ≤ ((16 k - 16) r + 4 k - 2) n` for `k ≥ 2` and `2 n ≤ A_k(r)`. For `k = 3` this is a
bound of order `n log* n`. -/
theorem maxLength_three_le_of_le_ackermannHierarchy (hk : 2 ≤ k)
    (h : 2 * n ≤ ackermannHierarchy k r) :
    maxLength 3 n ≤ ((16 * k - 16) * r + (4 * k - 2)) * n := by
  rw [maxLength_three_eq_maxBlockLength]
  refine (maxBlockLength_three_le_of_le_ackermannHierarchy hk h n).trans (le_of_eq ?_)
  rw [show 16 * k - 16 = 4 * (4 * k - 4) by omega]
  ring

/-- **`λ_3(n) = O(n α(n))`**, with the inverse Ackermann function `α`: a Davenport–Schinzel sequence
of order `3` with `n` letters has length at most `70 n α(n)`. Section 7.4 of J. Matoušek, *Lectures
on Discrete Geometry*. -/
theorem maxLength_three_le_inverseAckermann (n : ℕ) :
    maxLength 3 n ≤ 70 * n * inverseAckermann n := by
  have h0 := one_le_inverseAckermann n
  refine (maxLength_three_le_of_le_ackermannHierarchy (k := inverseAckermann n + 1) (r := 4)
    (by omega) (two_mul_le_ackermannHierarchy_inverseAckermann n)).trans ?_
  calc _ ≤ 70 * inverseAckermann n * n := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end DavenportSchinzel

end TopComb
