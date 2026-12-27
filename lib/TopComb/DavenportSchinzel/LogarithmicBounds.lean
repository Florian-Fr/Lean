module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Log
public import TopComb.DavenportSchinzel.Recurrence

/-!
# Bounds of order `n log^(s-2) n` for Davenport–Schinzel sequences of order `s`

The recurrence for sequences with blocks is used for two parts with the same number of blocks. It
gives by induction `ψ_s(2^k, n) ≤ A (k + 1)^(s-2) 2^k + B n` with constants `A` and `B` that depend
only on `s`. In order to pass to arbitrary sequences, one cuts a sequence of order `s` into factors
in which exactly `D` different letters occur. If one takes from every factor each of its letters
once, then one obtains a word with blocks of length `D`. If `D` is a large multiple of
`log^(s-2) n`, then the bound for words with blocks shows that the number `r` of the factors is at
most `2 B n / D`. Since each factor has length at most of order `D^2`, the whole sequence has length
at most of order `r D^2 ≤ 2 B n D`.

## Main results

* `TopComb.DavenportSchinzel.exists_maxBlockLength_two_pow_le`: the bound for `ψ_s(2^k, n)`.
* `TopComb.DavenportSchinzel.exists_maxBlockLength_le_mul_log_pow`:
  `ψ_s(m, n) ≤ C_s (m + n) log^(s-2) (m + 1)`.
* `TopComb.DavenportSchinzel.exists_maxLength_le_mul_log_pow`: `λ_s(n) ≤ C_s n log^(s-2) (n + 1)`.
* `TopComb.DavenportSchinzel.exists_maxLength_le_rpow`: `λ_s(n) ≤ C n^(1+ε)`, for all `s` and `ε`.
* `TopComb.DavenportSchinzel.maxLength_succ_eq_maxBlockLength`: `λ_{s+1}(n) = ψ_{s+1}^s(n, n)`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.4, Exercise 1.
-/

@[expose] public section

open List

namespace TopComb

variable {α : Type*}

/-- A Davenport–Schinzel sequence of order `s + 1` in which `n` letters occur is the concatenation
of at most `n` sequences of order `s`: it is cut after the last occurrence of every letter. -/
theorem IsDavenportSchinzel.hasBlocks [DecidableEq α] {s : ℕ} {w : List α}
    (h : IsDavenportSchinzel (s + 1) w) : DavenportSchinzel.HasBlocks s w.toFinset.card w := by
  -- every block ends with a letter `h`, and its other letters are `h` or occur in a later block
  let good : List (List α) → Prop := List.rec True fun l B ih =>
    (∃ t h, l = t ++ [h] ∧ ∀ y ∈ t, y = h ∨ y ∈ B.flatten) ∧ ih
  have key : ∀ w : List α, ∃ L : List (List α), L.flatten = w ∧ L.length ≤ w.toFinset.card ∧
      good L := by
    intro w
    induction w with
    | nil => exact ⟨[], rfl, Nat.zero_le _, trivial⟩
    | cons x w ih =>
      obtain ⟨L, rfl, h2, h3⟩ := ih
      by_cases hx : x ∈ L.flatten
      · cases L with
        | nil => simp at hx
        | cons l B =>
          obtain ⟨⟨t, h, rfl, h4⟩, h5⟩ := h3
          refine ⟨((x :: t) ++ [h]) :: B, by simp, ?_, ⟨x :: t, h, rfl, ?_⟩, h5⟩
          · rwa [toFinset_cons, Finset.insert_eq_of_mem (mem_toFinset.2 hx)]
          · intro y hy
            rcases mem_cons.1 hy with rfl | hy
            · rw [flatten_cons, mem_append, mem_append, mem_singleton] at hx
              rcases hx with (hx | hx) | hx
              exacts [h4 _ hx, Or.inl hx, Or.inr hx]
            · exact h4 y hy
      · refine ⟨[x] :: L, rfl, ?_, ⟨[], x, rfl, by simp⟩, h3⟩
        rw [toFinset_cons, Finset.card_insert_of_notMem (by simpa using hx)]
        exact Nat.succ_le_succ h2
  obtain ⟨L, h1, h2, h3⟩ := key w
  refine ⟨L, h2, ?_, h1⟩
  subst h1
  clear h2
  induction L with
  | nil => simp
  | cons l B ih =>
    obtain ⟨⟨t, z, rfl, h4⟩, h5⟩ := h3
    rw [flatten_cons] at h
    simp only [mem_cons, forall_eq_or_imp]
    refine ⟨⟨h.isChain.infix ⟨[], _, rfl⟩, fun a b hab h6 => ?_⟩,
      ih h5 (h.of_infix ⟨_, [], append_nil _⟩)⟩
    -- the alternation is continued by one more letter
    set c := if Even (s + 2) then a else b with hc
    have h7 : DavenportSchinzel.alternating a b (s + 1 + 2) =
        DavenportSchinzel.alternating a b (s + 2) ++ [c] :=
      DavenportSchinzel.alternating_succ_eq_append a b (s + 2)
    refine h.not_sublist a b hab ?_
    rw [h7]
    by_cases hcz : c = z
    · refine Sublist.trans ?_ (sublist_append_left _ _)
      rw [hcz]
      refine Sublist.append ?_ (Sublist.refl _)
      obtain ⟨p, q, h8, h9, h10⟩ := sublist_append_iff.1 h6
      rcases sublist_singleton.1 h10 with rfl | rfl
      · rwa [h8, append_nil]
      · exfalso
        rw [DavenportSchinzel.alternating_succ_eq_append] at h8
        have h11 : (if Even (s + 1) then a else b) = z := by simpa using (append_inj' h8 rfl).2
        rw [← hcz, hc] at h11
        have h12 : Even (s + 2) ↔ ¬ Even (s + 1) := Nat.even_add_one
        by_cases h13 : Even (s + 1)
        · simp only [h12, h13, ite_true, not_true_eq_false, ite_false] at h11
          exact hab h11
        · simp only [h12, h13, ite_false, not_false_eq_true, ite_true] at h11
          exact hab h11.symm
    · refine h6.append (singleton_sublist.2 ?_)
      have h8 : c ∈ t ++ [z] := h6.subset (by
        rw [hc]
        split_ifs
        exacts [DavenportSchinzel.mem_alternating_left a b (by omega),
          DavenportSchinzel.mem_alternating_right a b (by omega)])
      have h9 : c ∈ t := (mem_append.1 h8).resolve_right fun h => hcz (mem_singleton.1 h)
      exact (h4 c h9).resolve_left hcz

namespace DavenportSchinzel

/-- **`λ_{s+1}(n) = ψ_{s+1}^s(n, n)`.** -/
theorem maxLength_succ_eq_maxBlockLength (s n : ℕ) :
    maxLength (s + 1) n = maxBlockLength (s + 1) s n n := by
  refine le_antisymm ?_ (maxBlockLength_le_maxLength _ _ _ _)
  obtain ⟨w, hw, h⟩ := exists_length_eq_maxLength (s + 1) n
  rw [← h]
  exact hw.length_le_maxBlockLength (hw.hasBlocks.mono (by
    simpa using Finset.card_le_univ w.toFinset)) (S := Finset.univ)
    (fun x _ => Finset.mem_univ x) (by simp)

/-! ### Sequences with blocks -/

/-- **The bound for `2 ^ k` blocks**: `ψ_{s+2}(2^k, n) ≤ A (k + 1)^s 2^k + B n` with constants that
depend only on `s`. -/
theorem exists_maxBlockLength_two_pow_le (s : ℕ) : ∃ A B : ℕ, ∀ k n,
    maxBlockLength (s + 2) 1 (2 ^ k) n ≤ A * (k + 1) ^ s * 2 ^ k + B * n := by
  induction s with
  | zero => exact ⟨0, 2, fun k n =>
      (maxBlockLength_le_maxLength _ _ _ _).trans (by simpa using maxLength_two_le n)⟩
  | succ s ih =>
    obtain ⟨A, B, h⟩ := ih
    refine ⟨2 * A + 4, 2 * B + 1, fun k => ?_⟩
    induction k with
    | zero =>
      intro n
      have := maxBlockLength_one_le_mul (s + 1 + 2) (2 ^ 0) n
      rw [pow_zero, one_mul] at this
      rw [pow_zero]
      exact this.trans ((Nat.le_mul_of_pos_left n (by omega)).trans (Nat.le_add_left _ _))
    | succ k ihk =>
      intro n
      obtain ⟨a, b, c, N, h1, h2, h3, h4⟩ :=
        maxBlockLength_recurrence (p := 2) (s + 1) n fun _ => 2 ^ k
      simp only [Fin.sum_univ_two, le_refl, ite_true, add_zero] at h1 h2 h3 h4
      have e : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      rw [e]
      refine h4.trans ?_
      have h5 : (k + 1) ^ (s + 1) + (k + 1) ^ s ≤ (k + 1 + 1) ^ (s + 1) := by
        calc (k + 1) ^ (s + 1) + (k + 1) ^ s = (k + 1) ^ s * (k + 1 + 1) := by ring
          _ ≤ (k + 1 + 1) ^ s * (k + 1 + 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
          _ = _ := by ring
      have h6 : 1 ≤ (k + 1) ^ s := Nat.one_le_pow _ _ (Nat.succ_pos k)
      have h7 := ihk (a 0)
      have h8 := ihk (a 1)
      have h9 := h k (b 0)
      have h10 := h k (b 1)
      have h11 := h k (c 0)
      have h12 := h k (c 1)
      have h13 : 2 ^ k * ((2 * A + 4) * ((k + 1) ^ (s + 1) + (k + 1) ^ s)) ≤
          2 ^ k * ((2 * A + 4) * (k + 1 + 1) ^ (s + 1)) := by gcongr
      have h14 : 2 ^ k * 1 ≤ 2 ^ k * (k + 1) ^ s := by gcongr
      have h15 : B * (b 0 + b 1) ≤ B * N := by gcongr
      have h16 : B * (c 0 + c 1) ≤ B * N := by gcongr
      have h17 : (2 * B + 1) * (a 0 + a 1 + N) ≤ (2 * B + 1) * n := by gcongr
      nlinarith

/-! ### Arbitrary sequences -/

/-- The length of a Davenport–Schinzel sequence of order `s` in which `q` letters occur is at most
`(s + 1) q ^ 2`. -/
theorem _root_.TopComb.IsDavenportSchinzel.length_le_mul_sq [DecidableEq α] {s : ℕ} {w : List α}
    (h : IsDavenportSchinzel s w) : w.length ≤ (s + 1) * w.toFinset.card ^ 2 := by
  rcases eq_or_ne w [] with rfl | h0
  · simp
  · have h1 := h.length_le (S := w.toFinset) fun x hx => mem_toFinset.2 hx
    have h2 : 1 ≤ w.toFinset.card := by
      obtain ⟨a, ha⟩ := exists_mem_of_ne_nil w h0
      exact Finset.card_pos.2 ⟨a, mem_toFinset.2 ha⟩
    have h3 := Nat.choose_le_pow w.toFinset.card 2
    nlinarith [Nat.one_le_pow 2 _ h2, Nat.mul_le_mul_left s h3]

private theorem two_pow_clog_le {m : ℕ} (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  rcases Nat.eq_or_lt_of_le hm with h | h
  · rw [← h]
    simp
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (Nat.clog_pos (b := 2) (by norm_num) h)
    have h4 := Nat.pow_pred_clog_lt_self 2 (x := m) (by omega)
    rw [hj, Nat.pred_succ] at h4
    rw [hj, pow_succ]
    omega

/-- If at least `D` letters occur in a word, then exactly `D` letters occur in some prefix. -/
private theorem exists_prefix [DecidableEq α] (w : List α) {D : ℕ} (h : D ≤ w.toFinset.card) :
    ∃ u v, w = u ++ v ∧ u.toFinset.card = D := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, by simpa using h.antisymm' (by simp)⟩
  | append_singleton w x ih =>
    rcases Nat.lt_or_ge w.toFinset.card D with h1 | h1
    · refine ⟨w ++ [x], [], (append_nil _).symm, le_antisymm ?_ h⟩
      have : (w ++ [x]).toFinset.card ≤ w.toFinset.card + 1 := by
        rw [toFinset_append]
        exact (Finset.card_union_le _ _).trans (by simp)
      omega
    · obtain ⟨u, v, h2, h3⟩ := ih h1
      exact ⟨u, v ++ [x], by rw [h2, append_assoc], h3⟩

/-- A word is the concatenation of factors in which exactly `D` letters occur and of a rest in which
fewer than `D` letters occur. -/
private theorem exists_factors [DecidableEq α] {D : ℕ} (hD : 1 ≤ D) (w : List α) :
    ∃ (L : List (List α)) (v : List α), w = L.flatten ++ v ∧ (∀ l ∈ L, l.toFinset.card = D) ∧
      v.toFinset.card < D := by
  induction hl : w.length using Nat.strong_induction_on generalizing w with
  | _ l ih =>
  subst hl
  rcases Nat.lt_or_ge w.toFinset.card D with h | h
  · exact ⟨[], w, rfl, by simp, h⟩
  · obtain ⟨u, v, rfl, hu⟩ := exists_prefix w h
    have hu0 : 0 < u.length := by
      rw [length_pos_iff_ne_nil]
      rintro rfl
      simp at hu
      omega
    obtain ⟨L, v', rfl, h1, h2⟩ := ih v.length (by rw [length_append]; omega) v rfl
    refine ⟨u :: L, v', by simp, ?_, h2⟩
    simp only [mem_cons, forall_eq_or_imp]
    exact ⟨hu, h1⟩

/-- **The bound with the binary logarithm**: `λ_{s+2}(n) ≤ C n (⌈log₂ n⌉ + 1)^s`. -/
theorem exists_maxLength_le_mul_clog_pow (s : ℕ) :
    ∃ C : ℕ, ∀ n, maxLength (s + 2) n ≤ C * n * (Nat.clog 2 n + 1) ^ s := by
  obtain ⟨A, B, hAB⟩ := exists_maxBlockLength_two_pow_le s
  refine ⟨(s + 3) * (2 * B + 1) * ((4 * A + 2) * (s + 3) ^ s), fun n => ?_⟩
  obtain ⟨w, hw, h⟩ := exists_length_eq_maxLength (s + 2) n
  rw [← h]
  have hcard : ∀ v : List (Fin n), v.toFinset.card ≤ n := fun v => by
    simpa using Finset.card_le_univ v.toFinset
  set K : ℕ := (s + 3) * (Nat.clog 2 n + 1) with hK
  have hK1 : 1 ≤ K ^ s := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (Nat.succ_pos _))
  set D : ℕ := 4 * A * K ^ s + 2 with hD
  obtain ⟨L, v, h1, h2, h3⟩ := exists_factors (D := D) (by omega) w
  have hlen : ∀ u, u <:+: w → u.length ≤ (s + 3) * u.toFinset.card ^ 2 :=
    fun u hu => (hw.of_infix hu).length_le_mul_sq
  -- the number of the factors
  have h4 : L.length * D ≤ 2 * B * n := by
    rcases Nat.eq_zero_or_pos L.length with h0 | h0
    · simp [h0]
    have h5 : ∀ L : List (List (Fin n)), (L.map dedup).flatten <+ L.flatten := by
      intro L
      induction L with
      | nil => simp
      | cons l L ih => simpa using (dedup_sublist l).append ih
    have h6 := length_le_maxBlockLength_add (s := s + 2) (m := L.length) (n := n)
      (w := (L.map dedup).flatten) (hasBlocks_one_iff.2 ⟨L.map dedup, by simp, by
        intro l hl
        obtain ⟨l, -, rfl⟩ := mem_map.1 hl
        exact nodup_dedup l, rfl⟩) (fun a b hab h' => hw.not_sublist a b hab
          (h'.trans ((h5 L).trans (h1 ▸ sublist_append_left _ _)))) (S := Finset.univ)
      (fun x _ => Finset.mem_univ x) (by simp)
    have h7 : (L.map dedup).flatten.length = L.length * D := by
      rw [length_flatten, map_map]
      exact sum_eq_length_nsmul _ _ (by
        intro x hx
        obtain ⟨l, hl, rfl⟩ := mem_map.1 hx
        exact (card_toFinset l).symm.trans (h2 l hl)) |>.trans (by simp)
    set k := Nat.clog 2 L.length with hk
    have h8 : L.length ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) _
    have h9 : 2 ^ k ≤ 2 * L.length := two_pow_clog_le h0
    have h10 : k + 1 ≤ K := by
      have h11 : L.length ≤ w.length := by
        rw [h1, length_append]
        have : L.length ≤ L.length * D := Nat.le_mul_of_pos_right _ (by omega)
        have := (h5 L).length_le
        omega
      have h12 : L.length ≤ 2 ^ (s + 2 + 2 * Nat.clog 2 n) := by
        calc L.length ≤ (s + 3) * n ^ 2 := h11.trans ((hlen w infix_rfl).trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hcard w) 2)))
          _ ≤ 2 ^ (s + 2) * (2 ^ Nat.clog 2 n) ^ 2 := by
              gcongr
              · exact Nat.lt_two_pow_self
              · exact Nat.le_pow_clog (by norm_num) n
          _ = _ := by rw [← pow_mul, ← pow_add, mul_comm 2]
      have h13 : k ≤ s + 2 + 2 * Nat.clog 2 n := Nat.clog_le_of_le_pow h12
      rw [hK]
      nlinarith [Nat.zero_le (s * Nat.clog 2 n)]
    have h11 : maxBlockLength (s + 2) 1 L.length n ≤ A * K ^ s * (2 * L.length) + B * n :=
      (maxBlockLength_mono _ _ h8 le_rfl).trans ((hAB k n).trans (by gcongr))
    rw [h7] at h6
    have h12 : L.length * D = 2 * (A * K ^ s * (2 * L.length)) + 2 * L.length := by
      rw [hD]
      ring
    nlinarith
  -- the length
  have h5 : ∀ M : List (List (Fin n)), (∀ l ∈ M, l.length ≤ (s + 3) * D ^ 2) →
      M.flatten.length ≤ M.length * ((s + 3) * D ^ 2) := by
    intro M hM
    rw [length_flatten]
    refine (sum_le_length_nsmul _ ((s + 3) * D ^ 2) fun x hx => ?_).trans (by simp)
    obtain ⟨l, hl, rfl⟩ := mem_map.1 hx
    exact hM l hl
  have h6 := h5 L fun l hl => h2 l hl ▸ hlen l
    ((infix_of_mem_flatten hl).trans (h1 ▸ (prefix_append _ _).isInfix))
  have h7 : v.length ≤ (s + 3) * (n * D) := by
    refine (hlen v (h1 ▸ (suffix_append _ _).isInfix)).trans (Nat.mul_le_mul_left _ ?_)
    rw [pow_two]
    exact Nat.mul_le_mul (hcard v) h3.le
  have h8 : D ≤ (4 * A + 2) * K ^ s := by
    rw [hD]
    nlinarith
  calc w.length = L.flatten.length + v.length := by rw [← length_append, ← h1]
    _ ≤ L.length * ((s + 3) * D ^ 2) + (s + 3) * (n * D) := Nat.add_le_add h6 h7
    _ = (s + 3) * D * (L.length * D + n) := by ring
    _ ≤ (s + 3) * D * (2 * B * n + n) := by gcongr
    _ = (s + 3) * (2 * B + 1) * n * D := by ring
    _ ≤ (s + 3) * (2 * B + 1) * n * ((4 * A + 2) * K ^ s) := by gcongr
    _ = _ := by rw [hK, mul_pow]; ring

/-! ### Real logarithms -/

private theorem clog_add_one_le {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.clog 2 n + 1 : ℕ) : ℝ) ≤ 5 * Real.log (n + 1) := by
  have h1 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h2 : Real.log 2 ≤ Real.log (n + 1) := by
    refine Real.log_le_log (by norm_num) ?_
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst h
    simp only [Nat.clog_one_right, zero_add, Nat.cast_one] at h2 ⊢
    linarith
  · have h3 : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' h3
    have h4 := two_pow_clog_le hn
    rw [hj, pow_succ] at h4
    have h5 : (j : ℝ) * Real.log 2 ≤ Real.log (n + 1) := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      have : ((2 ^ j : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ^ j ≤ n)
      push_cast at this
      linarith
    rw [hj]
    push_cast
    have h6 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith

/-- **`ψ_s(m, n) ≤ C_s (m + n) log^(s-2) (m + 1)`** for `s ≥ 2`. -/
theorem exists_maxBlockLength_le_mul_log_pow {s : ℕ} (hs : 2 ≤ s) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ,
    (maxBlockLength s 1 m n : ℝ) ≤ C * (m + n) * Real.log (m + 1) ^ (s - 2) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨A, B, hAB⟩ := exists_maxBlockLength_two_pow_le s
  rw [Nat.add_sub_cancel]
  refine ⟨(2 * A + B) * 5 ^ s, by positivity, fun m n => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h := maxBlockLength_one_le_mul (s + 2) 0 n
    rw [zero_mul, Nat.le_zero] at h
    rw [h, Nat.cast_zero, zero_add, zero_add, Real.log_one]
    positivity
  have h1 := clog_add_one_le hm
  have h2 : 2 ^ Nat.clog 2 m ≤ 2 * m := two_pow_clog_le hm
  have h3 : maxBlockLength (s + 2) 1 m n ≤ A * (Nat.clog 2 m + 1) ^ s * (2 * m) + B * n :=
    (maxBlockLength_mono _ _ (Nat.le_pow_clog (by norm_num) m) le_rfl).trans
      ((hAB _ n).trans (by gcongr))
  have h4 : maxBlockLength (s + 2) 1 m n ≤ (2 * A + B) * (m + n) * (Nat.clog 2 m + 1) ^ s := by
    have h5 : 1 ≤ (Nat.clog 2 m + 1) ^ s := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h6 := Nat.mul_le_mul_left (B * n) h5
    nlinarith [Nat.zero_le (A * n * (Nat.clog 2 m + 1) ^ s),
      Nat.zero_le (B * m * (Nat.clog 2 m + 1) ^ s)]
  calc (maxBlockLength (s + 2) 1 m n : ℝ)
      ≤ (((2 * A + B) * (m + n) * (Nat.clog 2 m + 1) ^ s : ℕ) : ℝ) := Nat.cast_le.2 h4
    _ = (2 * A + B) * (m + n) * ((Nat.clog 2 m + 1 : ℕ) : ℝ) ^ s := by push_cast; ring
    _ ≤ (2 * A + B) * (m + n) * (5 * Real.log (m + 1)) ^ s := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- **`λ_s(n) ≤ C_s n log^(s-2) (n + 1)`** for `s ≥ 2`, with a constant that depends only on
`s`. -/
theorem exists_maxLength_le_mul_log_pow {s : ℕ} (hs : 2 ≤ s) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    (maxLength s n : ℝ) ≤ C * n * Real.log (n + 1) ^ (s - 2) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨C, hC⟩ := exists_maxLength_le_mul_clog_pow s
  rw [Nat.add_sub_cancel]
  refine ⟨C * 5 ^ s, by positivity, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc (maxLength (s + 2) n : ℝ) ≤ ((C * n * (Nat.clog 2 n + 1) ^ s : ℕ) : ℝ) :=
        Nat.cast_le.2 (hC n)
    _ = C * n * ((Nat.clog 2 n + 1 : ℕ) : ℝ) ^ s := by push_cast; ring
    _ ≤ C * n * (5 * Real.log (n + 1)) ^ s := by
        gcongr
        exact clog_add_one_le hn
    _ = _ := by rw [mul_pow]; ring

/-- **`λ_s(n) ≤ C n^(1+ε)`** for every order `s` and every `ε > 0`, where `C` depends only on `s`
and `ε`. -/
theorem exists_maxLength_le_rpow (s : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    (maxLength s n : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨C, hC0, hC⟩ := exists_maxLength_le_mul_log_pow (s := s + 2) (by omega)
  rw [Nat.add_sub_cancel] at hC
  set δ : ℝ := ε / (s + 1)
  have hδ : 0 < δ := by positivity
  refine ⟨C * (2 ^ ε / δ ^ s), by positivity, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [maxLength_zero_right, Nat.cast_zero]
    positivity
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.log (n + 1) ^ s ≤ (n + 1 : ℝ) ^ ε / δ ^ s := by
    calc Real.log (n + 1) ^ s ≤ ((n + 1 : ℝ) ^ δ / δ) ^ s :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith))
            (Real.log_le_rpow_div (by positivity) hδ) s
      _ = (n + 1 : ℝ) ^ (δ * s) / δ ^ s := by
          rw [div_pow, Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ ≤ (n + 1 : ℝ) ^ ε / δ ^ s := by
          gcongr
          · linarith
          · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith
  have h2 : (n + 1 : ℝ) ^ ε ≤ 2 ^ ε * n ^ ε := by
    rw [← Real.mul_rpow (by norm_num) hn0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hε.le
  calc (maxLength s n : ℝ) ≤ maxLength (s + 2) n :=
        Nat.cast_le.2 (maxLength_mono_order (by omega) n)
    _ ≤ C * n * Real.log (n + 1) ^ s := hC n
    _ ≤ C * n * ((2 ^ ε * n ^ ε) / δ ^ s) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = C * (2 ^ ε / δ ^ s) * (n * n ^ ε) := by ring
    _ = _ := by rw [Real.rpow_add hn0, Real.rpow_one]

end DavenportSchinzel

end TopComb
