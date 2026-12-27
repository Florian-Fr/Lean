module

public import TopComb.DavenportSchinzel.Blocks

/-!
# A recurrence for Davenport–Schinzel sequences with blocks

Let a Davenport–Schinzel sequence of order `s + 2` be the concatenation of `p` parts. A letter that
occurs in the part `k` is *local* if it occurs in no other part. Otherwise it is *starting* if it
occurs in no part before `k`, *ending* if it occurs in no part after `k`, and *middle* in the
remaining case. The starting letters of the part form a word without an alternation of length
`s + 3`, since such an alternation continues in a later part, and the same holds for the ending
letters. The middle letters form a word without an alternation of length `s + 2`, since it continues
at both sides.

If the part `k` is divided into `m_k` blocks without repeated letters, then after the restriction to
the letters of one kind at most `m_k` letters have to be deleted to remove equal adjacent letters.

## Main results

* `TopComb.DavenportSchinzel.exists_decomposition`: the decomposition for words.
* `TopComb.DavenportSchinzel.length_le_recurrence`,
  `TopComb.DavenportSchinzel.maxBlockLength_recurrence`: for `m = m_1 + ⋯ + m_p` there are numbers
  with `n_1 + ⋯ + n_p + N ≤ n`, `∑ n'_k ≤ N` and `∑ n''_k ≤ N` such that `ψ_{s+2}(m, n)` is at most
  `4 m + ∑ ψ_{s+2}(m_k, n_k) + ∑ ψ_{s+1}(m_k, n'_k) + ∑ ψ_{s+1}(m_k, n''_k) + ψ_{s+2}^s(p, N)`,
  where the last term is not needed for `p ≤ 2`.
* `TopComb.DavenportSchinzel.maxBlockLength_three_recurrence`: the case of order `3`, in the form
  `ψ_3(m, n) ≤ 4 m + 4 N + ψ_3(p, N) + ∑ ψ_3(m_k, n_k)` with `n = N + ∑ n_k`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.4: Proposition 7.4.2 and Exercise 1.
-/

@[expose] public section

open List

namespace TopComb.DavenportSchinzel

variable {α : Type*} {s n p : ℕ}

private def Before (V : Fin p → List α) (k : Fin p) (x : α) : Prop := ∃ i < k, x ∈ V i

private def After (V : Fin p → List α) (k : Fin p) (x : α) : Prop := ∃ j, k < j ∧ x ∈ V j

private theorem length_eq_add_add_add (w : List α) (P Q : α → Prop) (f₁ f₂ f₃ f₄ : α → Bool)
    (h₁ : ∀ x, f₁ x = true ↔ ¬ P x ∧ ¬ Q x) (h₂ : ∀ x, f₂ x = true ↔ ¬ P x ∧ Q x)
    (h₃ : ∀ x, f₃ x = true ↔ P x ∧ ¬ Q x) (h₄ : ∀ x, f₄ x = true ↔ P x ∧ Q x) :
    w.length = (w.filter f₁).length + (w.filter f₂).length + (w.filter f₃).length +
      (w.filter f₄).length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases hP : P x <;> by_cases hQ : Q x <;>
      simp only [filter_cons, h₁, h₂, h₃, h₄, hP, hQ, length_cons, not_true_eq_false,
        not_false_eq_true, and_true, and_false, ite_true, ite_false] <;> omega

/-- **The decomposition of a Davenport–Schinzel sequence** of order `s + 2` that is the
concatenation of the parts `V 0, …, V (p - 1)`, where `V k` is divided into `m k` blocks without
repeated letters. The words `loc k`, `st k`, `en k` and `mid k` consist of the local, starting,
ending and middle letters of the part `V k`, from which at most `4 (m 0 + ⋯ + m (p - 1))` letters
are deleted. They are Davenport–Schinzel sequences of the orders `s + 2`, `s + 1`, `s + 1` and `s`,
and the concatenation of the words `mid k` is one of order `s + 2`. -/
theorem exists_decomposition {V : Fin p → List α} {m : Fin p → ℕ}
    (hb : ∀ k, HasBlocks 1 (m k) (V k)) (hW : IsDavenportSchinzel (s + 2) (ofFn V).flatten) :
    ∃ loc st en mid : Fin p → List α,
      (∀ k, IsDavenportSchinzel (s + 2) (loc k) ∧ HasBlocks 1 (m k) (loc k) ∧
        ∀ x ∈ loc k, x ∈ V k ∧ (¬ ∃ i < k, x ∈ V i) ∧ ¬ ∃ j, k < j ∧ x ∈ V j) ∧
      (∀ k, IsDavenportSchinzel (s + 1) (st k) ∧ HasBlocks 1 (m k) (st k) ∧
        ∀ x ∈ st k, x ∈ V k ∧ (¬ ∃ i < k, x ∈ V i) ∧ ∃ j, k < j ∧ x ∈ V j) ∧
      (∀ k, IsDavenportSchinzel (s + 1) (en k) ∧ HasBlocks 1 (m k) (en k) ∧
        ∀ x ∈ en k, x ∈ V k ∧ (∃ i < k, x ∈ V i) ∧ ¬ ∃ j, k < j ∧ x ∈ V j) ∧
      (∀ k, IsDavenportSchinzel s (mid k) ∧
        ∀ x ∈ mid k, x ∈ V k ∧ (∃ i < k, x ∈ V i) ∧ ∃ j, k < j ∧ x ∈ V j) ∧
      IsDavenportSchinzel (s + 2) (ofFn mid).flatten ∧
      ∑ k, (V k).length ≤ ∑ k, (loc k).length + ∑ k, (st k).length + ∑ k, (en k).length +
        ∑ k, (mid k).length + 4 * ∑ k, m k := by
  classical
  have hV : ∀ k, V k <+ (ofFn V).flatten := sublist_flatten_ofFn V
  -- restriction of a part to some of its letters
  have key : ∀ P : Fin p → α → Prop, ∃ f : Fin p → α → Bool, (∀ k x, f k x = true ↔ P k x) ∧
      ∃ u : Fin p → List α, ∀ k, u k <+ V k ∧ (∀ x ∈ u k, P k x) ∧ (u k).IsChain (· ≠ ·) ∧
        ((V k).filter (f k)).length + min 1 ((V k).filter (f k)).length ≤ (u k).length + m k ∧
        (u k).length ≤ ((V k).filter (f k)).length := by
    intro P
    refine ⟨fun k x => decide (P k x), fun k x => decide_eq_true_iff, ?_⟩
    choose u h1 h2 h3 using fun k => ((hb k).sublist filter_sublist
      (v := (V k).filter fun x => decide (P k x))).exists_isChain
    exact ⟨u, fun k => ⟨(h1 k).trans filter_sublist,
      fun x hx => of_decide_eq_true (mem_filter.1 ((h1 k).subset hx)).2, h2 k, h3 k,
      (h1 k).length_le⟩⟩
  obtain ⟨f₁, hf₁, loc, hloc⟩ := key fun k x => ¬ Before V k x ∧ ¬ After V k x
  obtain ⟨f₂, hf₂, st, hst⟩ := key fun k x => ¬ Before V k x ∧ After V k x
  obtain ⟨f₃, hf₃, en, hen⟩ := key fun k x => Before V k x ∧ ¬ After V k x
  obtain ⟨f₄, hf₄, mid', hmid'⟩ := key fun k x => Before V k x ∧ After V k x
  choose l1 l2 l3 l4 l5 using hloc
  choose s1 s2 s3 s4 s5 using hst
  choose e1 e2 e3 e4 e5 using hen
  choose m1 m2 m3 m4 m5 using hmid'
  obtain ⟨mid, h1, h2, h3⟩ := exists_collapse mid' m3
  have hmid : ∀ k, mid k <+ V k := fun k => (h1 k).trans (m1 k)
  refine ⟨loc, st, en, mid, fun k => ⟨hW.sublist ((l1 k).trans (hV k)) (l3 k),
    (hb k).sublist (l1 k), fun x hx => ⟨(l1 k).subset hx, l2 k x hx⟩⟩,
    fun k => ⟨⟨s3 k, fun a b hab h => ?_⟩,
    (hb k).sublist (s1 k), fun x hx => ⟨(s1 k).subset hx, s2 k x hx⟩⟩,
    fun k => ⟨⟨e3 k, fun a b hab h => ?_⟩, (hb k).sublist (e1 k),
    fun x hx => ⟨(e1 k).subset hx, e2 k x hx⟩⟩, fun k => ⟨⟨?_, fun a b hab h => ?_⟩,
    fun x hx => ⟨(hmid k).subset hx, m2 k x ((h1 k).subset hx)⟩⟩, hW.sublist
    (flatten_ofFn_sublist hmid) h2, ?_⟩
  · -- the alternation of starting letters continues in a later part
    have h4 : (if Even (s + 1 + 2) then a else b) ∈ st k := by
      split_ifs
      exacts [h.subset (mem_alternating_left a b (by omega)),
        h.subset (mem_alternating_right a b (by omega))]
    obtain ⟨j, hj, hj'⟩ := (s2 k _ h4).2
    refine hW.not_sublist a b hab (Sublist.trans ?_ (append_sublist_flatten_ofFn V hj))
    rw [show s + 2 + 2 = s + 1 + 2 + 1 by omega, alternating_succ_eq_append]
    exact (h.trans (s1 k)).append (singleton_sublist.2 hj')
  · -- the alternation of ending letters is preceded by a letter in an earlier part
    obtain ⟨i, hi, hi'⟩ := (e2 k _ (h.subset (mem_alternating_right a b (by omega)))).1
    refine hW.not_sublist b a hab.symm (Sublist.trans ?_ (append_sublist_flatten_ofFn V hi))
    exact (singleton_sublist.2 hi').append (h.trans (e1 k))
  · exact h2.infix (infix_of_mem_flatten (mem_ofFn.2 ⟨k, rfl⟩))
  · -- the alternation of middle letters continues at both sides
    have h' := h.trans (h1 k)
    obtain ⟨i, hi, hi'⟩ := (m2 k _ (h'.subset (mem_alternating_right a b (by omega)))).1
    have h4 : (if Even (s + 2 + 1) then b else a) ∈ mid' k := by
      split_ifs
      exacts [h'.subset (mem_alternating_right a b (by omega)),
        h'.subset (mem_alternating_left a b (by omega))]
    obtain ⟨j, hj, hj'⟩ := (m2 k _ h4).2
    refine hW.not_sublist b a hab.symm
      (Sublist.trans ?_ (append_append_sublist_flatten_ofFn V hi hj))
    rw [alternating_succ_eq_append, alternating_succ, cons_append]
    exact (singleton_sublist.2 hi').append ((h'.trans (m1 k)).append (singleton_sublist.2 hj'))
  · have h4 : ∀ k, (V k).length + min 1 (mid' k).length ≤
        (loc k).length + (st k).length + (en k).length + (mid' k).length + 4 * m k := by
      intro k
      have := length_eq_add_add_add (V k) (Before V k) (After V k) _ _ _ _
        (hf₁ k) (hf₂ k) (hf₃ k) (hf₄ k)
      have := l4 k
      have := s4 k
      have := e4 k
      have := m4 k
      have := m5 k
      omega
    have h5 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h4 k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h5
    omega

open Classical in
/-- **The recurrence for words.** Let the Davenport–Schinzel sequence of order `s + 2` be the
concatenation of the parts `V 0, …, V (p - 1)`, where `V k` is divided into `m k` blocks without
repeated letters, and let its letters belong to a set with at most `n` elements. Then there are
numbers `a k` of local letters, `b k` of starting letters, `c k` of ending letters and the number
`N` of letters that occur in at least two parts such that the length is bounded by the sum of the
largest lengths for these numbers. The last term, for the middle letters, is not needed if there are
at most two parts. -/
theorem length_le_recurrence {V : Fin p → List α} {m : Fin p → ℕ}
    (hb : ∀ k, HasBlocks 1 (m k) (V k)) (hW : IsDavenportSchinzel (s + 2) (ofFn V).flatten)
    {S : Finset α} (hS : ∀ k, ∀ x ∈ V k, x ∈ S) (hn : S.card ≤ n) :
    ∃ (a b c : Fin p → ℕ) (N : ℕ), ∑ k, a k + N ≤ n ∧ ∑ k, b k ≤ N ∧ ∑ k, c k ≤ N ∧
      ∑ k, (V k).length ≤ 4 * ∑ k, m k + ∑ k, maxBlockLength (s + 2) 1 (m k) (a k) +
        ∑ k, maxBlockLength (s + 1) 1 (m k) (b k) + ∑ k, maxBlockLength (s + 1) 1 (m k) (c k) +
        if p ≤ 2 then 0 else maxBlockLength (s + 2) s p N := by
  obtain ⟨loc, st, en, mid, h1, h2, h3, h4, h5, h6⟩ := exists_decomposition hb hW
  set A : Fin p → Finset α := fun k =>
    {x ∈ S | x ∈ V k ∧ (¬ ∃ i < k, x ∈ V i) ∧ ¬ ∃ j, k < j ∧ x ∈ V j} with hA
  set B : Fin p → Finset α := fun k =>
    {x ∈ S | x ∈ V k ∧ (¬ ∃ i < k, x ∈ V i) ∧ ∃ j, k < j ∧ x ∈ V j} with hB
  set C : Fin p → Finset α := fun k =>
    {x ∈ S | x ∈ V k ∧ (∃ i < k, x ∈ V i) ∧ ¬ ∃ j, k < j ∧ x ∈ V j} with hC
  set T : Finset α := {x ∈ S | ∃ i j, i < j ∧ x ∈ V i ∧ x ∈ V j} with hT
  have dA : ∑ k, (A k).card = (Finset.univ.biUnion A).card := by
    refine (Finset.card_biUnion fun i _ j _ hij => Finset.disjoint_left.2 fun x hx hy => ?_).symm
    simp only [hA, Finset.mem_filter] at hx hy
    rcases lt_or_gt_of_ne hij with h | h
    exacts [hy.2.2.1 ⟨i, h, hx.2.1⟩, hx.2.2.1 ⟨j, h, hy.2.1⟩]
  have dB : ∑ k, (B k).card = (Finset.univ.biUnion B).card := by
    refine (Finset.card_biUnion fun i _ j _ hij => Finset.disjoint_left.2 fun x hx hy => ?_).symm
    simp only [hB, Finset.mem_filter] at hx hy
    rcases lt_or_gt_of_ne hij with h | h
    exacts [hy.2.2.1 ⟨i, h, hx.2.1⟩, hx.2.2.1 ⟨j, h, hy.2.1⟩]
  have dC : ∑ k, (C k).card = (Finset.univ.biUnion C).card := by
    refine (Finset.card_biUnion fun i _ j _ hij => Finset.disjoint_left.2 fun x hx hy => ?_).symm
    simp only [hC, Finset.mem_filter] at hx hy
    rcases lt_or_gt_of_ne hij with h | h
    exacts [hx.2.2.2 ⟨j, h, hy.2.1⟩, hy.2.2.2 ⟨i, h, hx.2.1⟩]
  refine ⟨fun k => (A k).card, fun k => (B k).card, fun k => (C k).card, T.card, ?_, ?_, ?_, ?_⟩
  · rw [dA, ← Finset.card_union_of_disjoint]
    · refine (Finset.card_le_card (Finset.union_subset (fun x hx => ?_)
        (Finset.filter_subset _ _))).trans hn
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hx
      exact (Finset.mem_filter.1 hk).1
    · refine Finset.disjoint_left.2 fun x hx hy => ?_
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨-, i, j, hij, hi, hj⟩ := Finset.mem_filter.1 hy
      obtain ⟨-, -, hk1, hk2⟩ := Finset.mem_filter.1 hk
      by_cases h : k < j
      · exact hk2 ⟨j, h, hj⟩
      · exact hk1 ⟨i, hij.trans_le (not_lt.1 h), hi⟩
  · rw [dB]
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨h0, hk1, -, j, hj, hj'⟩ := Finset.mem_filter.1 hk
    exact Finset.mem_filter.2 ⟨h0, k, j, hj, hk1, hj'⟩
  · rw [dC]
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨h0, hk1, ⟨i, hi, hi'⟩, -⟩ := Finset.mem_filter.1 hk
    exact Finset.mem_filter.2 ⟨h0, i, k, hi, hi', hk1⟩
  have h7 : ∑ k, (loc k).length ≤ ∑ k, maxBlockLength (s + 2) 1 (m k) (A k).card :=
    Finset.sum_le_sum fun k _ => (h1 k).1.length_le_maxBlockLength (h1 k).2.1 (S := A k)
      (fun x hx => Finset.mem_filter.2 ⟨hS k x ((h1 k).2.2 x hx).1, (h1 k).2.2 x hx⟩) le_rfl
  have h8 : ∑ k, (st k).length ≤ ∑ k, maxBlockLength (s + 1) 1 (m k) (B k).card :=
    Finset.sum_le_sum fun k _ => (h2 k).1.length_le_maxBlockLength (h2 k).2.1 (S := B k)
      (fun x hx => Finset.mem_filter.2 ⟨hS k x ((h2 k).2.2 x hx).1, (h2 k).2.2 x hx⟩) le_rfl
  have h9 : ∑ k, (en k).length ≤ ∑ k, maxBlockLength (s + 1) 1 (m k) (C k).card :=
    Finset.sum_le_sum fun k _ => (h3 k).1.length_le_maxBlockLength (h3 k).2.1 (S := C k)
      (fun x hx => Finset.mem_filter.2 ⟨hS k x ((h3 k).2.2 x hx).1, (h3 k).2.2 x hx⟩) le_rfl
  have h10 : ∑ k, (mid k).length ≤ if p ≤ 2 then 0 else maxBlockLength (s + 2) s p T.card := by
    split_ifs with hp
    · refine (Finset.sum_eq_zero fun k _ => ?_).le
      rw [length_eq_zero_iff, eq_nil_iff_forall_not_mem]
      intro x hx
      obtain ⟨-, ⟨i, hi, -⟩, j, hj, -⟩ := (h4 k).2 x hx
      omega
    · rw [← length_flatten_ofFn]
      refine h5.length_le_maxBlockLength (hasBlocks_iff_exists_fin.2 ⟨mid, fun k => (h4 k).1, rfl⟩)
        (S := T) (fun x hx => ?_) le_rfl
      obtain ⟨_, hl, hx⟩ := mem_flatten.1 hx
      obtain ⟨k, rfl⟩ := mem_ofFn.1 hl
      obtain ⟨hk, ⟨i, hi, hi'⟩, -⟩ := (h4 k).2 x hx
      exact Finset.mem_filter.2 ⟨hS k x hk, i, k, hi, hi', hk⟩
  beta_reduce
  omega

/-- **The recurrence for the numbers `ψ_s(m, n)`** with `m = m_1 + ⋯ + m_p`. The term
`ψ_{s+2}^s(p, N)` is not needed for `p ≤ 2`. -/
theorem maxBlockLength_recurrence (s n : ℕ) (m : Fin p → ℕ) :
    ∃ (a b c : Fin p → ℕ) (N : ℕ), ∑ k, a k + N ≤ n ∧ ∑ k, b k ≤ N ∧ ∑ k, c k ≤ N ∧
      maxBlockLength (s + 2) 1 (∑ k, m k) n ≤ 4 * ∑ k, m k +
        ∑ k, maxBlockLength (s + 2) 1 (m k) (a k) + ∑ k, maxBlockLength (s + 1) 1 (m k) (b k) +
        ∑ k, maxBlockLength (s + 1) 1 (m k) (c k) +
        if p ≤ 2 then 0 else maxBlockLength (s + 2) s p N := by
  obtain ⟨w, hw, hb, h⟩ := exists_length_eq_maxBlockLength (s + 2) 1 (∑ k, m k) n
  obtain ⟨V, hV, rfl⟩ := hb.exists_split
  rw [← h, length_flatten_ofFn]
  exact length_le_recurrence hV hw (S := Finset.univ) (fun k x _ => Finset.mem_univ x) (by simp)

/-- **The recurrence for order `3`**: if `m = m_1 + ⋯ + m_p`, then there is a partition
`n = n_1 + ⋯ + n_p + N` with `ψ_3(m, n) ≤ 4 m + 4 N + ψ_3(p, N) + ∑ ψ_3(m_k, n_k)`. -/
theorem maxBlockLength_three_recurrence (n : ℕ) (m : Fin p → ℕ) :
    ∃ (a : Fin p → ℕ) (N : ℕ), ∑ k, a k + N = n ∧
      maxBlockLength 3 1 (∑ k, m k) n ≤ 4 * ∑ k, m k + 4 * N + maxBlockLength 3 1 p N +
        ∑ k, maxBlockLength 3 1 (m k) (a k) := by
  obtain ⟨a, b, c, N, h1, h2, h3, h4⟩ := maxBlockLength_recurrence 1 n m
  have h5 : ∀ d : Fin p → ℕ, ∑ k, maxBlockLength (1 + 1) 1 (m k) (d k) ≤ 2 * ∑ k, d k := by
    intro d
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      (maxBlockLength_le_maxLength _ _ _ _).trans (maxLength_two_le _)
  refine ⟨a, n - ∑ k, a k, by omega, h4.trans ?_⟩
  have h6 : (if p ≤ 2 then 0 else maxBlockLength (1 + 2) 1 p N) ≤
      maxBlockLength 3 1 p (n - ∑ k, a k) := by
    split_ifs
    · exact Nat.zero_le _
    · exact maxBlockLength_mono 3 1 le_rfl (by omega)
  have h7 := h5 b
  have h8 := h5 c
  simp only [Nat.reduceAdd] at h6 h7 h8 ⊢
  omega

end TopComb.DavenportSchinzel
