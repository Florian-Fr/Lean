module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.GetD
public import TopComb.DavenportSchinzel.MaximalLengths

/-!
# Davenport–Schinzel sequences that are divided into blocks

If a word is the concatenation of `m` words without equal adjacent letters, then equal adjacent
letters occur only at the ends of the parts, and it suffices to delete at most one letter for each
part in order to remove them. The number `ψ_s^t(m, n)` is the largest length of a
Davenport–Schinzel sequence of order `s` with `n` letters that is the concatenation of at most `m`
Davenport–Schinzel sequences of order `t`. For `t = 1` the parts are the words without repeated
letters, and one writes `ψ_s(m, n)`.

## Main definitions

* `TopComb.DavenportSchinzel.HasBlocks t m w`: the word `w` is the concatenation of at most `m`
  Davenport–Schinzel sequences of order `t`.
* `TopComb.DavenportSchinzel.maxBlockLength s t m n`: the number `ψ_s^t(m, n)`.

## Main results

* `TopComb.DavenportSchinzel.exists_collapse`: removal of equal adjacent letters between blocks.
* `TopComb.IsDavenportSchinzel.length_le_maxBlockLength`: the bound for every type of letters.
* `TopComb.DavenportSchinzel.maxBlockLength_mono`: monotonicity in `m` and `n`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.4.
-/

@[expose] public section

open List

namespace TopComb

variable {α β : Type*}

namespace DavenportSchinzel

/-! ### Concatenations of finitely many words -/

theorem length_flatten_ofFn {p : ℕ} (v : Fin p → List α) :
    (ofFn v).flatten.length = ∑ k, (v k).length := by
  rw [length_flatten, map_ofFn, sum_ofFn]
  rfl

theorem flatten_ofFn_sublist {p : ℕ} {u v : Fin p → List α} (h : ∀ k, u k <+ v k) :
    (ofFn u).flatten <+ (ofFn v).flatten := by
  induction p with
  | zero => simp
  | succ p ih =>
    simp only [ofFn_succ, flatten_cons]
    exact (h 0).append (ih fun k => h k.succ)

theorem sublist_flatten_ofFn {p : ℕ} (v : Fin p → List α) (k : Fin p) : v k <+ (ofFn v).flatten :=
  sublist_flatten_of_mem (mem_ofFn.2 ⟨k, rfl⟩)

theorem append_sublist_flatten_ofFn {p : ℕ} (v : Fin p → List α) {i j : Fin p} (h : i < j) :
    v i ++ v j <+ (ofFn v).flatten := by
  induction p with
  | zero => exact i.elim0
  | succ p ih =>
    simp only [ofFn_succ, flatten_cons]
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt h)
    cases i using Fin.cases with
    | zero => exact (Sublist.refl _).append (sublist_flatten_ofFn (fun k => v k.succ) j)
    | succ i =>
      exact (ih (fun k => v k.succ) (Fin.succ_lt_succ_iff.1 h)).trans (sublist_append_right _ _)

theorem append_append_sublist_flatten_ofFn {p : ℕ} (v : Fin p → List α) {i j k : Fin p}
    (h : i < j) (h' : j < k) : v i ++ (v j ++ v k) <+ (ofFn v).flatten := by
  induction p with
  | zero => exact i.elim0
  | succ p ih =>
    simp only [ofFn_succ, flatten_cons]
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt h)
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt h')
    cases i using Fin.cases with
    | zero =>
      exact (Sublist.refl _).append
        (append_sublist_flatten_ofFn (fun k => v k.succ) (Fin.succ_lt_succ_iff.1 h'))
    | succ i =>
      exact (ih (fun k => v k.succ) (Fin.succ_lt_succ_iff.1 h) (Fin.succ_lt_succ_iff.1 h')).trans
        (sublist_append_right _ _)

/-! ### Removal of equal adjacent letters -/

/-- **Removal of equal adjacent letters.** Let the words `v k` have no equal adjacent letters. In
every nonempty word with one exception at most one letter can be deleted such that the concatenation
has no equal adjacent letters. -/
theorem exists_collapse {p : ℕ} (v : Fin p → List α) (h : ∀ k, (v k).IsChain (· ≠ ·)) :
    ∃ u : Fin p → List α, (∀ k, u k <+ v k) ∧ (ofFn u).flatten.IsChain (· ≠ ·) ∧
      ∑ k, (v k).length + min 1 (∑ k, (v k).length) ≤
        ∑ k, (u k).length + ∑ k, min 1 (v k).length := by
  induction p with
  | zero => exact ⟨v, fun k => k.elim0, by simp, by simp⟩
  | succ p ih =>
    obtain ⟨u, h1, h2, h3⟩ := ih (fun k => v k.succ) fun k => h k.succ
    have key : ∃ u₀, u₀ <+ v 0 ∧ (u₀ ++ (ofFn u).flatten).IsChain (· ≠ ·) ∧
        (v 0).length ≤ u₀.length + min 1 (v 0).length ∧
        (∑ k : Fin p, (v k.succ).length = 0 → u₀ = v 0) := by
      rcases eq_nil_or_concat' (v 0) with h0 | ⟨l, x, h0⟩
      · exact ⟨[], nil_sublist _, by simpa using h2, by simp [h0], fun _ => h0.symm⟩
      · by_cases hx : x ∈ (ofFn u).flatten.head?
        · refine ⟨l, h0 ▸ sublist_append_left _ _, isChain_append.2 ⟨?_, h2, ?_⟩, by simp [h0], ?_⟩
          · exact ((isChain_append.1 (h0 ▸ h 0))).1
          · intro y hy z hz
            rw [Option.mem_unique hz hx]
            exact (isChain_append.1 (h0 ▸ h 0)).2.2 y hy x (by simp)
          · intro h4
            have h5 := length_pos_of_mem (mem_of_mem_head? hx)
            have h6 := (flatten_ofFn_sublist h1).length_le
            rw [length_flatten_ofFn (fun k => v k.succ), h4] at h6
            omega
        · refine ⟨v 0, Sublist.refl _, isChain_append.2 ⟨h 0, h2, ?_⟩, Nat.le_add_right _ _,
            fun _ => rfl⟩
          rintro y hy z hz rfl
          rw [h0, getLast?_concat, Option.mem_some_iff] at hy
          exact hx (hy ▸ hz)
    obtain ⟨u₀, h4, h5, h6, h7⟩ := key
    refine ⟨Fin.cons u₀ u, fun k => ?_, ?_, ?_⟩
    · cases k using Fin.cases with
      | zero => exact h4
      | succ k => exact h1 k
    · simpa [ofFn_succ] using h5
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rcases Nat.eq_zero_or_pos (∑ k : Fin p, (v k.succ).length) with h8 | h8
      · rw [h7 h8]
        omega
      · omega

/-! ### Words with blocks -/

/-- The word `w` is the concatenation of at most `m` Davenport–Schinzel sequences of order `t`. -/
def HasBlocks (t m : ℕ) (w : List α) : Prop :=
  ∃ L : List (List α), L.length ≤ m ∧ (∀ l ∈ L, IsDavenportSchinzel t l) ∧ L.flatten = w

variable {s t m n : ℕ} {v w : List α}

theorem HasBlocks.mono {m' : ℕ} (h : HasBlocks t m w) (hm : m ≤ m') : HasBlocks t m' w :=
  h.imp fun _ h => ⟨h.1.trans hm, h.2⟩

/-- The blocks of order `1` are the words without repeated letters. -/
theorem hasBlocks_one_iff : HasBlocks 1 m w ↔
    ∃ L : List (List α), L.length ≤ m ∧ (∀ l ∈ L, l.Nodup) ∧ L.flatten = w := by
  simp only [HasBlocks, IsDavenportSchinzel.one_iff_nodup]

theorem hasBlocks_zero_iff : HasBlocks t 0 w ↔ w = [] := by
  constructor
  · rintro ⟨L, h, -, rfl⟩
    rw [length_eq_zero_iff.1 (Nat.le_zero.1 h), flatten_nil]
  · rintro rfl
    exact ⟨[], by simp⟩

/-- Words with blocks indexed by `Fin m`. -/
theorem hasBlocks_iff_exists_fin : HasBlocks t m w ↔
    ∃ v : Fin m → List α, (∀ k, IsDavenportSchinzel t (v k)) ∧ (ofFn v).flatten = w := by
  constructor
  · rintro ⟨L, h, h1, rfl⟩
    refine ⟨fun k => L.getD k [], fun k => ?_, ?_⟩
    · by_cases hk : (k : ℕ) < L.length
      · beta_reduce
        rw [getD_eq_getElem _ _ hk]
        exact h1 _ (getElem_mem hk)
      · beta_reduce
        rw [getD_eq_default _ _ (not_lt.1 hk)]
        exact .nil t
    · induction L generalizing m with
      | nil => simp
      | cons l L ih =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt (Nat.zero_lt_of_lt h))
        rw [ofFn_succ, flatten_cons, flatten_cons]
        congr 1
        simpa using ih (Nat.le_of_succ_le_succ h) fun l hl => h1 l (mem_cons_of_mem _ hl)
  · rintro ⟨v, h, rfl⟩
    exact ⟨ofFn v, (length_ofFn).le, fun l hl => by
      obtain ⟨k, rfl⟩ := mem_ofFn.1 hl
      exact h k, rfl⟩

theorem HasBlocks.map (h : HasBlocks t m w) {f : α → β} (hf : Set.InjOn f {x | x ∈ w}) :
    HasBlocks t m (w.map f) := by
  obtain ⟨L, h1, h2, rfl⟩ := h
  refine ⟨L.map (·.map f), by simpa using h1, fun l hl => ?_, by rw [map_flatten]⟩
  obtain ⟨l', hl', rfl⟩ := mem_map.1 hl
  exact (h2 l' hl').map (hf.mono fun x hx => mem_flatten.2 ⟨l', hl', hx⟩)

/-- A subsequence of a word with blocks without repeated letters has such blocks. -/
theorem HasBlocks.sublist (h : HasBlocks 1 m w) (hv : v <+ w) : HasBlocks 1 m v := by
  obtain ⟨L, h1, h2, rfl⟩ := hasBlocks_one_iff.1 h
  refine hasBlocks_one_iff.2 ?_
  clear h
  induction L generalizing m v with
  | nil => exact ⟨[], h1, by simp, (sublist_nil.1 hv).symm⟩
  | cons l L ih =>
    rw [flatten_cons] at hv
    obtain ⟨a, b, rfl, ha, hb⟩ := sublist_append_iff.1 hv
    obtain ⟨L', h3, h4, rfl⟩ := ih (m := L.length) le_rfl
      (fun l hl => h2 l (mem_cons_of_mem _ hl)) hb
    refine ⟨a :: L', (Nat.succ_le_succ h3).trans h1, ?_, flatten_cons⟩
    simp only [mem_cons, forall_eq_or_imp]
    exact ⟨(h2 l mem_cons_self).sublist ha, h4⟩

/-- Concatenation of words with blocks. -/
theorem hasBlocks_flatten_ofFn {p : ℕ} {v : Fin p → List α} {m : Fin p → ℕ}
    (h : ∀ k, HasBlocks t (m k) (v k)) : HasBlocks t (∑ k, m k) (ofFn v).flatten := by
  choose L h1 h2 h3 using h
  refine ⟨(ofFn L).flatten, ?_, fun l hl => ?_, ?_⟩
  · rw [length_flatten_ofFn]
    exact Finset.sum_le_sum fun k _ => h1 k
  · obtain ⟨_, hL, hl⟩ := mem_flatten.1 hl
    obtain ⟨k, rfl⟩ := mem_ofFn.1 hL
    exact h2 k l hl
  · rw [flatten_flatten, map_ofFn]
    congr 2
    exact funext h3

/-- A word with `m_1 + ⋯ + m_p` blocks is the concatenation of words with `m_k` blocks. -/
theorem HasBlocks.exists_split {p : ℕ} {m : Fin p → ℕ} (h : HasBlocks t (∑ k, m k) w) :
    ∃ v : Fin p → List α, (∀ k, HasBlocks t (m k) (v k)) ∧ (ofFn v).flatten = w := by
  induction p generalizing w with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty, hasBlocks_zero_iff] at h
    exact ⟨fun _ => [], fun k => k.elim0, by simp [h]⟩
  | succ p ih =>
    obtain ⟨L, h1, h2, rfl⟩ := h
    rw [Fin.sum_univ_succ] at h1
    obtain ⟨v, h3, h4⟩ := ih (m := fun k => m k.succ) (w := (L.drop (m 0)).flatten)
      ⟨L.drop (m 0), by rw [length_drop]; omega, fun l hl => h2 l (mem_of_mem_drop hl), rfl⟩
    refine ⟨Fin.cons (L.take (m 0)).flatten v, fun k => ?_, ?_⟩
    · cases k using Fin.cases with
      | zero => exact ⟨L.take (m 0), length_take_le _ _, fun l hl => h2 l (mem_of_mem_take hl), rfl⟩
      | succ k => exact h3 k
    · simp only [ofFn_succ, Fin.cons_zero, Fin.cons_succ, flatten_cons, h4]
      rw [← flatten_append, take_append_drop]

/-- **Removal of equal adjacent letters** in a word with `m` blocks: at most `m` letters are
deleted, and at most `m - 1` letters if the word is not empty. -/
theorem HasBlocks.exists_isChain (h : HasBlocks t m w) :
    ∃ u, u <+ w ∧ u.IsChain (· ≠ ·) ∧ w.length + min 1 w.length ≤ u.length + m := by
  obtain ⟨v, h1, rfl⟩ := hasBlocks_iff_exists_fin.1 h
  obtain ⟨u, h2, h3, h4⟩ := exists_collapse v fun k => (h1 k).isChain
  refine ⟨_, flatten_ofFn_sublist h2, h3, ?_⟩
  rw [length_flatten_ofFn, length_flatten_ofFn]
  have : ∑ k, min 1 (v k).length ≤ ∑ _k : Fin m, 1 :=
    Finset.sum_le_sum fun k _ => Nat.min_le_left _ _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
  omega

/-! ### The largest length -/

/-- **The number `ψ_s^t(m, n)`**: the largest length of a Davenport–Schinzel sequence of order `s`
with letters from a set of `n` elements that is the concatenation of at most `m`
Davenport–Schinzel sequences of order `t`. For `t = 1` the blocks are the words without repeated
letters, and this is the number `ψ_s(m, n)`. -/
noncomputable def maxBlockLength (s t m n : ℕ) : ℕ :=
  sSup {ℓ | ∃ w : List (Fin n), IsDavenportSchinzel s w ∧ HasBlocks t m w ∧ w.length = ℓ}

private theorem bddAbove_blockLength (s t m n : ℕ) : BddAbove
    {ℓ | ∃ w : List (Fin n), IsDavenportSchinzel s w ∧ HasBlocks t m w ∧ w.length = ℓ} := by
  refine ⟨maxLength s n, ?_⟩
  rintro _ ⟨w, hw, -, rfl⟩
  simpa using hw.length_le_maxLength_card

/-- The number `ψ_s^t(m, n)` is attained. -/
theorem exists_length_eq_maxBlockLength (s t m n : ℕ) : ∃ w : List (Fin n),
    IsDavenportSchinzel s w ∧ HasBlocks t m w ∧ w.length = maxBlockLength s t m n := by
  have h : {ℓ | ∃ w : List (Fin n),
      IsDavenportSchinzel s w ∧ HasBlocks t m w ∧ w.length = ℓ}.Nonempty :=
    ⟨0, [], .nil s, ⟨[], by simp⟩, rfl⟩
  exact Nat.sSup_mem h (bddAbove_blockLength s t m n)

end DavenportSchinzel

open DavenportSchinzel

/-- **The length of a Davenport–Schinzel sequence of order `s` with `m` blocks of order `t` is at
most `ψ_s^t(m, n)`** if its letters belong to a set with at most `n` elements. -/
theorem IsDavenportSchinzel.length_le_maxBlockLength {s t m n : ℕ} {w : List α}
    (h : IsDavenportSchinzel s w) (hb : HasBlocks t m w) {S : Finset α} (hS : ∀ x ∈ w, x ∈ S)
    (hn : S.card ≤ n) : w.length ≤ maxBlockLength s t m n := by
  classical
  cases w with
  | nil => exact Nat.zero_le _
  | cons a w =>
    have ha : 0 < n := (Finset.card_pos.2 ⟨a, hS a mem_cons_self⟩).trans_le hn
    obtain ⟨e⟩ : Nonempty (S ↪ Fin n) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hn)
    have hf : Set.InjOn (fun x => if hx : x ∈ S then e ⟨x, hx⟩ else ⟨0, ha⟩)
        {x | x ∈ a :: w} := by
      intro x hx y hy hxy
      simp only [hS x hx, hS y hy, dite_true] at hxy
      simpa using e.injective hxy
    exact le_csSup (bddAbove_blockLength s t m n) ⟨_, h.map hf, hb.map hf, length_map _⟩

namespace DavenportSchinzel

variable {s t m n : ℕ}

theorem maxBlockLength_le_maxLength (s t m n : ℕ) : maxBlockLength s t m n ≤ maxLength s n := by
  obtain ⟨w, hw, -, h⟩ := exists_length_eq_maxBlockLength s t m n
  rw [← h]
  simpa using hw.length_le_maxLength_card

/-- The numbers `ψ_s^t(m, n)` are monotone in `m` and in `n`. -/
theorem maxBlockLength_mono (s t : ℕ) {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    maxBlockLength s t m n ≤ maxBlockLength s t m' n' := by
  obtain ⟨w, hw, hb, h⟩ := exists_length_eq_maxBlockLength s t m n
  rw [← h]
  exact hw.length_le_maxBlockLength (hb.mono hm) (S := Finset.univ) (fun x _ => Finset.mem_univ x)
    (by simpa using hn)

/-- `ψ_s(m, n) ≤ m n`: each of the blocks has at most `n` letters. -/
theorem maxBlockLength_one_le_mul (s m n : ℕ) : maxBlockLength s 1 m n ≤ m * n := by
  obtain ⟨w, -, hb, h⟩ := exists_length_eq_maxBlockLength s 1 m n
  rw [← h]
  obtain ⟨v, h1, rfl⟩ := hasBlocks_iff_exists_fin.1 hb
  rw [length_flatten_ofFn]
  refine (Finset.sum_le_sum fun k _ => (?_ : _ ≤ n)).trans (by simp)
  simpa using (h1 k).nodup.length_le_card

/-- The length of a word with `m` blocks without repeated letters that has no alternation of length
`s + 2` is at most `ψ_s(m, n) + m`. -/
theorem length_le_maxBlockLength_add {w : List α} (hb : HasBlocks 1 m w)
    (h : ∀ a b, a ≠ b → ¬ alternating a b (s + 2) <+ w) {S : Finset α} (hS : ∀ x ∈ w, x ∈ S)
    (hn : S.card ≤ n) : w.length ≤ maxBlockLength s 1 m n + m := by
  obtain ⟨u, h1, h2, h3⟩ := hb.exists_isChain
  have h4 : IsDavenportSchinzel s u := ⟨h2, fun a b hab h' => h a b hab (h'.trans h1)⟩
  have := h4.length_le_maxBlockLength (hb.sublist h1) (fun x hx => hS x (h1.subset hx)) hn
  omega

end DavenportSchinzel

end TopComb
