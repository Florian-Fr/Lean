module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Sym.Card
public import TopComb.GraphAsymptotics.GrowthScale
public import TopComb.GraphAsymptotics.WordsAndSets

/-!
# The number of tuples of words and multisets for all contents

This file counts the tuples of `n` words and `m` multisets of labels whose content is a given
multiset `c`. In contrast to the case of a set of labels, the content can have repeated labels. For
the contents `paddedContent k α` with a fixed `α` the number is a polynomial in `k` up to finitely
many `k`; the file gives its leading term.

## Main definitions

* `TopComb.GraphAsymptotics.partCount m n c`: the number of tuples of `m` multisets and `n` words
  with content `c`.

## Main results

* `TopComb.GraphAsymptotics.card_part_eq_partCount`: the number of tuples depends only on the
  numbers of words and multisets.
* `TopComb.GraphAsymptotics.partCount_succ`: a word is empty, or a letter can be removed from it.
* `TopComb.GraphAsymptotics.partCount_zero_right`: the number of tuples of multisets.
* `TopComb.GraphAsymptotics.isPaddedBounded_partCount`: the numbers are padded bounded with the
  exponent `m + n`.
* `TopComb.GraphAsymptotics.isLittleO_partCount_sub`: **the leading term**. For `e = m + n - 1` it
  is `|α|! / ∏ α_j! * binom (n + |α| - 1) |α| / (|α| + e)! * k ^ (|α| + e)`, where the numbers
  `α_j` are the multiplicities of the labels in `α`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Theorem 5.1.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Multiset

universe u v w

namespace TopComb.GraphAsymptotics

variable {W W' : Type*} {M M' : Type*} {I : Type w} {m n : ℕ}

open WordsAndSets

/-! ### The number of tuples -/

/-- **The number of tuples of `m` multisets and `n` words** of labels with the content `c`. -/
def partCount (m n : ℕ) (c : Multiset I) : ℕ := Nat.card (Part (Fin n) (Fin m) c)

/-- Tuples of words and multisets for other index sets. -/
def partCongr (e : W ≃ W') (f : M ≃ M') (c : Multiset I) : Part W M c ≃ Part W' M' c :=
  Equiv.subtypeEquiv
    { toFun p := ⟨p.word ∘ e.symm, p.set ∘ f.symm⟩
      invFun p := ⟨p.word ∘ e, p.set ∘ f⟩
      left_inv p := by simp [Function.comp_assoc]
      right_inv p := by simp [Function.comp_assoc] } fun p => by
    simp only [content, Equiv.coe_fn_mk, Function.comp_apply]
    rw [finsum_comp_equiv e.symm (f := fun w => (p.word w : Multiset I)),
      finsum_comp_equiv f.symm (f := p.set)]

/-- The number of tuples depends only on the numbers of words and multisets. -/
theorem card_part_eq_partCount (W M : Type*) [Finite W] [Finite M] (c : Multiset I) :
    Nat.card (Part W M c) = partCount (Nat.card M) (Nat.card W) c :=
  Nat.card_congr (partCongr (Finite.equivFin W) (Finite.equivFin M) c)

/-- For a set of labels, the number of tuples is `mapWordCount m n k`. -/
theorem partCount_val (m n : ℕ) (c : Finset I) : partCount m n c.val = mapWordCount m n c.card := by
  rw [partCount, card_part, Nat.card_fin, Nat.card_fin]

/-- A letter and a tuple with total content `c` are an element `l` of `c` and a tuple with the
content that arises from `c` by the removal of `l`. -/
def shiftPartEquivErase [DecidableEq I] (W M : Type*) (c : Multiset I) :
    ShiftPart W M c ≃ Σ l : c.toFinset, Part W M (c.erase l) where
  toFun z := ⟨⟨z.1, mem_toFinset.2 (mem_of_le z.2.2.le (mem_cons_self _ _))⟩, z.2.1,
    (erase_cons_head z.1 _).symm.trans (congrArg (erase · z.1) z.2.2)⟩
  invFun z := ⟨z.1, z.2.1, by rw [z.2.2, cons_erase (mem_toFinset.1 z.1.2)]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The recursion for one more word**: the last word is empty, or a letter can be removed from its
beginning. -/
theorem partCount_succ [DecidableEq I] (m n : ℕ) (c : Multiset I) : partCount m (n + 1) c =
    partCount m n c + ∑ l ∈ c.toFinset, partCount m (n + 1) (c.erase l) := by
  have h1 : Nat.card {w : Fin (n + 1) // w ≠ 0} = n := by simp
  have : Finite (ShiftPart (Fin (n + 1)) (Fin m) c) := .of_equiv _ (shiftPartEquivErase _ _ c).symm
  rw [partCount, ← Nat.card_congr (partEquiv 0 c), Nat.card_sum, card_part_eq_partCount, h1,
    Nat.card_fin, Nat.card_congr (shiftPartEquivErase _ _ c), Nat.card_sigma]
  exact congrArg _ (Finset.sum_coe_sort c.toFinset fun l => partCount m (n + 1) (c.erase l))

/-- **The number of tuples of multisets** with content `c` is a product over the different labels in
`c`. -/
theorem partCount_zero_right [DecidableEq I] (m : ℕ) (c : Multiset I) :
    partCount m 0 c = ∏ l ∈ c.toFinset, m.multichoose (count l c) := by
  have h0 (p : WordsAndSets (Fin 0) (Fin m) I) : p.content = ∑ i, p.set i := by
    rw [content, finsum_of_isEmpty, zero_add, finsum_eq_sum_of_fintype]
  let f (p : Part (Fin 0) (Fin m) c) (l : c.toFinset) :
      {g : Fin m → ℕ // ∑ i, g i = count l.1 c} := ⟨fun i => count l.1 (p.1.set i), by
    rw [← count_sum', ← h0, p.2]⟩
  have hf : Function.Bijective f := by
    refine ⟨fun p q h => Subtype.ext (WordsAndSets.ext (funext isEmptyElim) (funext fun i => ?_)),
      fun g => ?_⟩
    · ext l
      by_cases hl : l ∈ c
      · exact congrFun (congrArg Subtype.val (congrFun h ⟨l, mem_toFinset.2 hl⟩)) i
      · rw [count_eq_zero_of_notMem fun h => hl (p.2 ▸ mem_of_le (set_le_content p.1 i) h),
          count_eq_zero_of_notMem fun h => hl (q.2 ▸ mem_of_le (set_le_content q.1 i) h)]
    · let s (i : Fin m) : Multiset I := ∑ l : c.toFinset, (g l).1 i • {l.1}
      have hs (i : Fin m) (l : c.toFinset) : count l.1 (s i) = (g l).1 i := by
        rw [count_sum', Finset.sum_eq_single l (fun l' _ h => ?_) (by simp)]
        · simp
        · simp [Subtype.ext_iff.not.1 (Ne.symm h)]
      refine ⟨⟨⟨isEmptyElim, s⟩, ?_⟩, funext fun l => Subtype.ext (funext fun i => hs i l)⟩
      rw [h0]
      ext l
      rw [count_sum']
      by_cases hl : l ∈ c.toFinset
      · exact (Finset.sum_congr rfl fun i _ => hs i ⟨l, hl⟩).trans (g ⟨l, hl⟩).2
      · rw [count_eq_zero_of_notMem (mt mem_toFinset.2 hl)]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [count_sum']
        refine Finset.sum_eq_zero fun l' _ => ?_
        have : l ≠ l'.1 := fun h => hl (h ▸ l'.2)
        simp [this]
  rw [partCount, Nat.card_congr (Equiv.ofBijective f hf), Nat.card_pi,
    ← Finset.prod_coe_sort c.toFinset]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype (Fin m) _), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_multichoose (Fin m), Fintype.card_fin]

/-- The number of tuples of multisets for a content with `j` zeros. -/
theorem partCount_zero_right_padZeros (m j : ℕ) (α : Multiset ℕ) : partCount m 0 (padZeros j α) =
    m.multichoose j * ∏ l ∈ α.toFinset, m.multichoose (count l α) := by
  have h1 : (0 : ℕ) ∉ α.toFinset.map (addRightEmbedding 1) := by simp
  have h2 : (padZeros j α).toFinset ⊆ insert 0 (α.toFinset.map (addRightEmbedding 1)) :=
    fun l hl => by
      rw [mem_toFinset, padZeros, mem_add] at hl
      refine Finset.mem_insert.2 (hl.imp (fun h => eq_of_mem_replicate h) fun h => ?_)
      simpa using h
  rw [partCount_zero_right, Finset.prod_subset h2 fun l _ hl => ?_, Finset.prod_insert h1,
    count_zero_padZeros, Finset.prod_map]
  · simp
  · rw [count_eq_zero_of_notMem (mt mem_toFinset.2 hl), Nat.multichoose_zero_right]

/-- **The numbers of tuples are padded bounded** with the exponent `m + n`: for a fixed `α`, the
number of tuples with content `paddedContent k α` lies in `O(k ^ (card α + m + n - 1))`. -/
theorem isPaddedBounded_partCount (m n : ℕ) : IsPaddedBounded (m + n) (partCount m n) := by
  induction n with
  | zero =>
    refine fun α => ⟨∏ l ∈ α.toFinset, m.multichoose (count l α), fun j => ?_⟩
    rw [partCount_zero_right_padZeros, mul_comm]
    exact Nat.mul_le_mul_left _ (multichoose_le_multichoose_left (Nat.le_add_left _ _) j)
  | succ n ih => exact isPaddedBounded_of_recursion ih fun c => (partCount_succ m n c).le

/-! ### The number of permutations of a multiset -/

/-- The number of permutations of a multiset is a sum over the first label. -/
theorem sum_countPerms_erase [DecidableEq I] {α : Multiset I} (h : α ≠ 0) :
    ∑ l ∈ α.toFinset, (α.erase l).countPerms = α.countPerms := by
  let P (β : Multiset I) : ℕ := ∏ l ∈ α.toFinset, (count l β).factorial
  have h1 (β : Multiset I) (hβ : β ≤ α) : P β * β.countPerms = (card β).factorial := by
    have h2 : β.toFinsupp.support ⊆ α.toFinset := by
      rw [toFinsupp_support]
      exact toFinset_subset.2 (subset_of_le hβ)
    rw [countPerms, Finsupp.multinomial_eq_of_support_subset h2]
    refine (Nat.multinomial_spec _ _).trans (congrArg _ ?_)
    exact sum_count_eq_card fun l hl => mem_toFinset.2 (mem_of_le hβ hl)
  have hP : 0 < P α := Finset.prod_pos fun _ _ => Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_left hP ?_
  rw [h1 α le_rfl, Finset.mul_sum]
  have h2 : ∀ l ∈ α.toFinset, P α * (α.erase l).countPerms =
      count l α * (card α - 1).factorial := fun l hl => by
    have h3 : count l α - 1 + 1 = count l α :=
      Nat.sub_add_cancel (one_le_count_iff_mem.2 (mem_toFinset.1 hl))
    have h4 : P α = count l α * P (α.erase l) := by
      simp only [P]
      rw [← Finset.mul_prod_erase _ _ hl, ← Finset.mul_prod_erase α.toFinset _ hl, ← mul_assoc,
        count_erase_self]
      refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun l' hl' => ?_)
      · rw [← h3, Nat.factorial_succ, Nat.add_sub_cancel]
      · rw [count_erase_of_ne (Finset.ne_of_mem_erase hl')]
    rw [h4, mul_assoc, h1 _ (erase_le l α), card_erase_of_mem (mem_toFinset.1 hl),
      Nat.pred_eq_sub_one]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_mul, toFinset_sum_count_eq,
    Nat.mul_factorial_pred (card_eq_zero.not.2 h)]

/-! ### The leading term -/

/-- The labels in `c` that are different from zero, decreased by one. -/
private def positivePart (c : Multiset ℕ) : Multiset ℕ := (c.filter (· ≠ 0)).map (· - 1)

private theorem positivePart_padZeros (j : ℕ) (α : Multiset ℕ) :
    positivePart (padZeros j α) = α := by
  rw [positivePart, padZeros, filter_add, filter_eq_nil.2 fun l hl => ?_, zero_add,
    filter_eq_self.2 fun l hl => ?_, Multiset.map_map]
  · simp
  · obtain ⟨l', -, rfl⟩ := mem_map.1 hl
    exact Nat.succ_ne_zero l'
  · simpa using eq_of_mem_replicate hl

/-- The leading term of `partCount m n`, as a function on all multisets. -/
private def leadCount (m n : ℕ) (c : Multiset ℕ) : ℕ :=
  (positivePart c).countPerms * n.multichoose (card (positivePart c)) *
    (card (positivePart c) + m + n).multichoose (count 0 c)

private theorem leadCount_padZeros (m n j : ℕ) (α : Multiset ℕ) : leadCount m n (padZeros j α) =
    α.countPerms * n.multichoose (card α) * (card α + m + n).multichoose j := by
  rw [leadCount, positivePart_padZeros, count_zero_padZeros]

/-- The leading terms satisfy the same recursion as the numbers of tuples. -/
private theorem leadCount_succ (m n : ℕ) (c : Multiset ℕ) : leadCount m (n + 1) c =
    leadCount m n c + ∑ l ∈ c.toFinset, leadCount m (n + 1) (c.erase l) := by
  obtain ⟨j, α, rfl⟩ := exists_padZeros_eq c
  rw [sum_toFinset_padZeros (leadCount m (n + 1))]
  simp only [leadCount_padZeros]
  have h1 : (card α + m + (n + 1)).multichoose j = (card α + m + n).multichoose j +
      if j = 0 then 0 else (card α + m + (n + 1)).multichoose (j - 1) := by
    cases j with
    | zero => simp
    | succ j =>
      rw [ite_eq_right (Nat.succ_ne_zero j), ← add_assoc, Nat.multichoose_succ_succ,
        Nat.add_sub_cancel]
  have h2 : ∑ l ∈ α.toFinset, (α.erase l).countPerms * (n + 1).multichoose (card (α.erase l)) *
      (card (α.erase l) + m + (n + 1)).multichoose j = if α = 0 then 0 else
        α.countPerms * (n + 1).multichoose (card α - 1) * (card α + m + n).multichoose j := by
    split_ifs with h
    · simp [h]
    · rw [← sum_countPerms_erase h, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      have h3 := card_erase_add_one (mem_toFinset.1 hl)
      rw [show card α - 1 = card (α.erase l) by omega,
        show card (α.erase l) + m + (n + 1) = card α + m + n by omega]
  have h3 : (n + 1).multichoose (card α) = n.multichoose (card α) +
      if α = 0 then 0 else (n + 1).multichoose (card α - 1) := by
    rcases eq_or_ne α 0 with rfl | h
    · simp
    · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (card_eq_zero.not.2 h)
      rw [ite_eq_right h, ha, Nat.multichoose_succ_succ, Nat.succ_sub_one]
  have h4 : (if j = 0 then 0 else α.countPerms * (n + 1).multichoose (card α) *
      (card α + m + (n + 1)).multichoose (j - 1)) = α.countPerms * (n + 1).multichoose (card α) *
        if j = 0 then 0 else (card α + m + (n + 1)).multichoose (j - 1) := by
    split_ifs <;> simp
  rw [h2, h4, h1, h3]
  split_ifs <;> ring

/-- The distance of the number of tuples from its leading term. -/
private def remainderCount (m n : ℕ) (c : Multiset ℕ) : ℕ :=
  ((partCount m n c : ℤ) - leadCount m n c).natAbs

private theorem remainderCount_succ_le (m n : ℕ) (c : Multiset ℕ) : remainderCount m (n + 1) c ≤
    remainderCount m n c + ∑ l ∈ c.toFinset, remainderCount m (n + 1) (c.erase l) := by
  have h1 : (partCount m (n + 1) c : ℤ) - leadCount m (n + 1) c = (partCount m n c -
      leadCount m n c) + ∑ l ∈ c.toFinset,
        ((partCount m (n + 1) (c.erase l) : ℤ) - leadCount m (n + 1) (c.erase l)) := by
    rw [partCount_succ, leadCount_succ, Finset.sum_sub_distrib]
    push_cast
    ring
  rw [remainderCount, h1]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left (Int.natAbs_sum_le _ _) _)

private theorem isPaddedBounded_remainderCount (m n : ℕ) (h : 1 ≤ m + n) :
    IsPaddedBounded (m + n - 1) (remainderCount m n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (h.trans_eq (Nat.zero_add n))
    induction n with
    | zero =>
      have h0 (c : Multiset ℕ) : remainderCount 0 0 c = 0 := by
        obtain ⟨j, α, rfl⟩ := exists_padZeros_eq c
        rw [remainderCount, leadCount_padZeros, partCount_zero_right_padZeros, Int.natAbs_eq_zero,
          sub_eq_zero]
        rcases eq_or_ne α 0 with rfl | hα
        · simp
        · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (card_eq_zero.not.2 hα)
          obtain ⟨l, hl⟩ := exists_mem_of_ne_zero hα
          obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (count_pos.2 hl).ne'
          rw [ha, Finset.prod_eq_zero (mem_toFinset.2 hl) (by rw [hb, Nat.multichoose_zero_succ]),
            Nat.multichoose_zero_succ, mul_zero, mul_zero, zero_mul]
      have h1 (k : ℕ) (c : Multiset ℕ) (hc : card c = k) : remainderCount 0 1 c = 0 := by
        induction k using Nat.strong_induction_on generalizing c with
        | _ k ih =>
          refine Nat.le_zero.1 ((remainderCount_succ_le 0 0 c).trans_eq ?_)
          rw [h0, zero_add]
          refine Finset.sum_eq_zero fun l hl => ih _ ?_ _ rfl
          rw [← hc]
          exact card_erase_lt_of_mem (mem_toFinset.1 hl)
      exact IsPaddedBounded.zero.mono fun c => (h1 _ c rfl).le
    | succ n ih =>
      exact isPaddedBounded_of_recursion (ih (Nat.le_add_left _ _))
        (remainderCount_succ_le 0 (n + 1))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [show m + 1 + n - 1 = m + n by omega]
    induction n with
    | zero =>
      intro α
      rcases eq_or_ne α 0 with rfl | hα
      · refine ⟨0, fun j => ?_⟩
        rw [remainderCount, leadCount_padZeros, partCount_zero_right_padZeros]
        simp
      · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (card_eq_zero.not.2 hα)
        refine ⟨∏ l ∈ α.toFinset, (m + 1).multichoose (count l α), fun j => ?_⟩
        rw [remainderCount, leadCount_padZeros, ha, Nat.multichoose_zero_succ, mul_zero, zero_mul,
          partCount_zero_right_padZeros, Nat.cast_zero, sub_zero, Int.natAbs_natCast, mul_comm]
        exact Nat.mul_le_mul_left _ (multichoose_le_multichoose_left (by omega) j)
    | succ n ih =>
      exact isPaddedBounded_of_recursion (ih (by omega)) (remainderCount_succ_le (m + 1) n)

/-- **The number of tuples up to lower order**: for a fixed `α`, the number of tuples of `m`
multisets and `n` words with content `padZeros j α` agrees with the product of the number of
permutations of `α`, of `binom (n + |α| - 1) |α|`, and of a binomial coefficient of degree
`|α| + m + n - 1` in `j`, up to a multiple of a binomial coefficient of smaller degree. -/
theorem exists_abs_partCount_sub_le (h : 1 ≤ m + n) (α : Multiset ℕ) : ∃ C : ℕ, ∀ j,
    |(partCount m n (padZeros j α) : ℤ) -
      (α.countPerms * n.multichoose (card α) * (card α + m + n).multichoose j : ℕ)| ≤
        (C * (card α + (m + n - 1)).multichoose j : ℕ) := by
  refine (isPaddedBounded_remainderCount m n h α).imp fun C hC j => ?_
  rw [Int.abs_eq_natAbs, ← leadCount_padZeros]
  exact Int.ofNat_le.2 (hC j)

/-- **The leading term of the number of tuples** of `m` multisets and `n` words with the content
`paddedContent k α`, for `m + n ≥ 1`. The first factor is the number `|α|! / ∏ α_j!` of permutations
of `α`, and the second factor is `binom (n + |α| - 1) |α|`. For `n = 0`, only `α = 0` gives a term
that is different from zero. This is the statement on dimensions that corresponds to Theorem 5.1 of
arXiv:2510.00201 for the invariants under the stabilizers of labellings. -/
theorem isLittleO_partCount_sub (h : 1 ≤ m + n) (α : Multiset ℕ) :
    (fun k => (partCount m n (paddedContent k α) : ℝ) - α.countPerms * n.multichoose (card α) /
      ((card α + (m + n - 1)).factorial : ℝ) * (k : ℝ) ^ (card α + (m + n - 1))) =o[atTop]
        fun k : ℕ => (k : ℝ) ^ (card α + (m + n - 1)) := by
  have h1 := isSmall_paddedScale_iff.1 (isPaddedBounded_remainderCount m n h).isSmall α
  have h2 : (fun k => (partCount m n (paddedContent k α) : ℝ) -
      leadCount m n (paddedContent k α)) =o[atTop]
        fun k : ℕ => (k : ℝ) ^ (card α + (m + n - 1)) := by
    refine (isBigO_of_le _ fun k => ?_).trans_isLittleO h1
    rw [remainderCount, Nat.cast_natAbs, Real.norm_eq_abs, Real.norm_eq_abs, Int.cast_abs, abs_abs]
    push_cast
    rfl
  have h3 : (fun k => ((card α + (m + n - 1) + 1).multichoose (k - card α) : ℝ)) ~[atTop]
      fun k : ℕ => 1 / ((card α + (m + n - 1)).factorial : ℝ) *
        (k : ℝ) ^ (card α + (m + n - 1)) :=
    ((isEquivalent_multichoose _).comp_tendsto (tendsto_sub_atTop_nat (card α))).trans
      (IsEquivalent.refl.mul ((isEquivalent_natCast_sub (card α)).pow _))
  have h4 := (h3.isLittleO.trans_isBigO ((isBigO_refl _ _).const_mul_left _)).const_mul_left
    (α.countPerms * n.multichoose (card α) : ℝ)
  refine (h2.add h4).congr_left fun k => ?_
  rw [paddedContent, leadCount_padZeros,
    show card α + m + n = card α + (m + n - 1) + 1 by omega, Pi.sub_apply]
  push_cast
  ring

end TopComb.GraphAsymptotics
