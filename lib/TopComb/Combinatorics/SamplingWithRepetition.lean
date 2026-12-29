module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Samples with and without repetition in a colored set

Let the elements of a finite set be colored, and let `k i` be a number for every color `i`. A set
with exactly `k i` elements of color `i`, for every `i`, is a sample without repetition. A tuple
with `k i` entries of color `i`, at fixed positions, is a sample with repetition.

* `TopComb.setsOfType c k`: the sets with exactly `k i` elements of color `i`.
* `TopComb.card_setsOfType`: their number is `∏ C(n i, k i)`, if there are `n i` elements of color
  `i`.
* `TopComb.sum_setsOfType_mul_le`: **if a function `F` on the subsets is decreasing with respect to
  inclusion, then the average of `F` over the sets with `k i` elements of color `i` is at most the
  average of `F` over the sets of the entries of all tuples with `k i` entries of color `i`.**

## References

* D. Bulavka, A. Goodarzi, M. Tancer, *Optimal bounds for the colorful fractional Helly theorem*,
  arXiv:2010.15765, Lemma 15 (i).
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-- The sets with exactly `k i` elements of color `i`, for every color `i`. -/
def setsOfType (c : α → κ) (k : κ → ℕ) : Finset (Finset α) := {s | ∀ i, #{v ∈ s | c v = i} = k i}

omit [DecidableEq α] in
theorem mem_setsOfType {c : α → κ} {k : κ → ℕ} {s : Finset α} :
    s ∈ setsOfType c k ↔ ∀ i, #{v ∈ s | c v = i} = k i := by simp [setsOfType]

/-- The number of the sets with `k i` elements of color `i` is a product of binomial coefficients.
-/
theorem card_setsOfType (c : α → κ) (k : κ → ℕ) :
    #(setsOfType c k) = ∏ i, (#{v | c v = i}).choose (k i) := by
  have h1 : ∏ i, (#{v | c v = i}).choose (k i) =
      #(Fintype.piFinset fun i => powersetCard (k i) ({v | c v = i} : Finset α)) := by
    rw [Fintype.card_piFinset]
    exact prod_congr rfl fun i _ => (card_powersetCard _ _).symm
  rw [h1]
  refine card_nbij' (fun s i => {v ∈ s | c v = i}) (fun t => univ.biUnion t) (fun s hs => ?_)
    (fun t ht => ?_) (fun s _ => ?_) fun t ht => ?_
  · exact mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_powersetCard.2
      ⟨filter_subset_filter _ (subset_univ s), mem_setsOfType.1 (mem_coe.1 hs) i⟩)
  · have h2 := fun i => mem_powersetCard.1 (Fintype.mem_piFinset.1 (mem_coe.1 ht) i)
    refine mem_coe.2 (mem_setsOfType.2 fun i => ?_)
    rw [← (h2 i).2]
    congr 1
    ext v
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      rwa [(mem_filter.1 ((h2 j).1 hj)).2]
    · exact fun hv => ⟨⟨i, hv⟩, (mem_filter.1 ((h2 i).1 hv)).2⟩
  · ext v
    simp
  · have h2 := fun i => mem_powersetCard.1 (Fintype.mem_piFinset.1 (mem_coe.1 ht) i)
    funext i
    ext v
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      rwa [(mem_filter.1 ((h2 j).1 hj)).2]
    · exact fun hv => ⟨⟨i, hv⟩, (mem_filter.1 ((h2 i).1 hv)).2⟩

/-- Pairs of a set of type `k` and an element of color `i` outside it correspond to pairs of a set
of type `k + e_i` and an element of color `i` in it. -/
theorem sum_setsOfType_insert (c : α → κ) (k : κ → ℕ) (i : κ) (F : Finset α → ℚ) :
    ∑ s ∈ setsOfType c k, ∑ v with c v = i ∧ v ∉ s, F (insert v s) =
      (k i + 1) * ∑ s ∈ setsOfType c (Function.update k i (k i + 1)), F s := by
  have h1 : ∀ s : Finset α, ∀ v ∉ s, c v = i →
      (insert v s ∈ setsOfType c (Function.update k i (k i + 1)) ↔ s ∈ setsOfType c k) := by
    intro s v hv hvi
    rw [mem_setsOfType, mem_setsOfType]
    refine forall_congr' fun j => ?_
    rw [filter_insert]
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left hvi, card_insert_of_notMem fun h => hv (mem_filter.1 h).1,
        Function.update_self]
      omega
    · rw [ite_eq_right fun h => hj (h.symm.trans hvi), Function.update_of_ne hj]
  have h2 : (k i + 1) * ∑ s ∈ setsOfType c (Function.update k i (k i + 1)), F s =
      ∑ s ∈ setsOfType c (Function.update k i (k i + 1)), ∑ v ∈ s with c v = i, F s := by
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [sum_const, mem_setsOfType.1 hs i, Function.update_self, nsmul_eq_mul]
    push_cast
    ring
  rw [h2, sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩) (fun p => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s, v⟩ h
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at h ⊢
    exact ⟨(h1 s v h.2.2 h.2.1).2 h.1, mem_insert_self v s, h.2.1⟩
  · rintro ⟨s, v⟩ h
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at h ⊢
    refine ⟨(h1 _ v (notMem_erase v s) h.2.2).1 ?_, h.2.2, notMem_erase v s⟩
    rw [insert_erase h.2.1]
    exact h.1
  · rintro ⟨s, v⟩ h
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at h
    simp [erase_insert h.2.2]
  · rintro ⟨s, v⟩ h
    simp only [mem_sigma, mem_filter] at h
    simp [insert_erase h.2.1]
  · rintro ⟨s, v⟩ h
    rfl

/-- One more element, with repetition allowed, compared with one more element without repetition. -/
theorem card_setsOfType_mul_sum_le (c : α → κ) (k : κ → ℕ) (i : κ) {F : Finset α → ℚ}
    (hF : Antitone F) :
    #(setsOfType c k) * #{v | c v = i} * ∑ s ∈ setsOfType c (Function.update k i (k i + 1)), F s ≤
      #(setsOfType c (Function.update k i (k i + 1))) *
        ∑ s ∈ setsOfType c k, ∑ v with c v = i, F (insert v s) := by
  set T := setsOfType c k with hT
  set T' := setsOfType c (Function.update k i (k i + 1)) with hT'
  set N := #{v | c v = i} with hN
  -- the number of the elements of color `i` outside a set of type `k`
  have h1 : ∀ s ∈ T, (#{v | c v = i ∧ v ∉ s} : ℚ) = N - k i := by
    intro s hs
    have h2 := card_filter_add_card_filter_not (s := ({v | c v = i} : Finset α)) (· ∈ s)
    rw [filter_filter, filter_filter] at h2
    have h3 : #{v | c v = i ∧ v ∈ s} = k i := by
      rw [← mem_setsOfType.1 hs i]
      congr 1
      ext v
      simp [and_comm]
    rw [h3] at h2
    rw [hN, ← h2]
    push_cast
    ring
  have h2 : (#T : ℚ) * (N - k i) = (k i + 1) * #T' := by
    have h3 := sum_setsOfType_insert c k i fun _ => 1
    simp only [sum_const, nsmul_eq_mul, mul_one] at h3
    rw [← hT, ← hT', sum_congr rfl h1, sum_const, nsmul_eq_mul] at h3
    exact h3
  have h3 : ∀ s ∈ T, (N : ℚ) * ∑ v with c v = i ∧ v ∉ s, F (insert v s) ≤
      (N - k i) * ∑ v with c v = i, F (insert v s) := by
    intro s hs
    have h4 : ∑ v with c v = i, F (insert v s) =
        k i * F s + ∑ v with c v = i ∧ v ∉ s, F (insert v s) := by
      rw [← sum_filter_add_sum_filter_not ({v | c v = i} : Finset α) (· ∈ s), filter_filter,
        filter_filter]
      congr 1
      rw [sum_congr rfl fun v hv => by rw [insert_eq_of_mem (mem_filter.1 hv).2.2], sum_const,
        nsmul_eq_mul, ← mem_setsOfType.1 hs i]
      congr 3
      ext v
      simp [and_comm]
    have h5 : ∑ v with c v = i ∧ v ∉ s, F (insert v s) ≤ (N - k i) * F s := by
      rw [← h1 s hs, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun v _ => hF (subset_insert v s)
    rw [h4]
    have h6 : (0 : ℚ) ≤ k i := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h5 h6]
  have h4 := sum_le_sum h3
  rw [← mul_sum, ← mul_sum, sum_setsOfType_insert c k i F, ← hT'] at h4
  have h5 : (0 : ℚ) < k i + 1 := by positivity
  have h6 : (0 : ℚ) ≤ #T := Nat.cast_nonneg _
  refine le_of_mul_le_mul_left ?_ h5
  calc (k i + 1 : ℚ) * (#T * N * ∑ s ∈ T', F s) =
        #T * (N * ((k i + 1) * ∑ s ∈ T', F s)) := by ring
    _ ≤ #T * ((N - k i) * ∑ s ∈ T, ∑ v with c v = i, F (insert v s)) :=
        mul_le_mul_of_nonneg_left h4 h6
    _ = #T * (N - k i) * ∑ s ∈ T, ∑ v with c v = i, F (insert v s) := by ring
    _ = _ := by rw [h2]; ring

/-- **Samples with and without repetition.** Let `F` be a function on the sets that is decreasing
with respect to inclusion, and let `a j` be colors. The average of `F` over the sets that have, for
every `i`, as many elements of color `i` as there are `j` with `a j = i` is at most the average of
`F` over the sets of the entries of the tuples `x` with `c (x j) = a j`. The case of an indicator
function is Lemma 15 (i) of D. Bulavka, A. Goodarzi, M. Tancer, *Optimal bounds for the colorful
fractional Helly theorem*, arXiv:2010.15765. -/
theorem sum_setsOfType_mul_le {n : ℕ} (c : α → κ) (a : Fin n → κ) {F : Finset α → ℚ}
    (hF : Antitone F) :
    (∏ j, #{v | c v = a j} : ℚ) * ∑ s ∈ setsOfType c (fun i => #{j | a j = i}), F s ≤
      #(setsOfType c fun i => #{j | a j = i}) *
        ∑ x : Fin n → α with ∀ j, c (x j) = a j, F (univ.image x) := by
  induction n generalizing F with
  | zero =>
    have h1 : setsOfType c (fun i => #{j | a j = i}) = {∅} := by
      ext s
      rw [mem_setsOfType, mem_singleton]
      constructor
      · intro h
        refine eq_empty_of_forall_notMem fun v hv => ?_
        have h2 := h (c v)
        simp only [univ_eq_empty, filter_empty, card_empty, card_eq_zero] at h2
        exact notMem_empty v (h2 ▸ mem_filter.2 ⟨hv, rfl⟩)
      · rintro rfl i
        simp
    rw [h1]
    simp
  | succ n ih =>
    set k : κ → ℕ := fun i => #{j | Fin.tail a j = i} with hk
    have hk' : (fun i => #{j | a j = i}) = Function.update k (a 0) (k (a 0) + 1) := by
      funext i
      rw [Fin.card_filter_univ_succ]
      by_cases hi : a 0 = i
      · subst hi
        rw [ite_eq_left rfl, Function.update_self]
        rfl
      · rw [ite_eq_right hi, Function.update_of_ne (Ne.symm hi)]
        rfl
    -- the sum over the tuples, with the first entry separated
    have h1 : ∑ x : Fin (n + 1) → α with ∀ j, c (x j) = a j, F (univ.image x) =
        ∑ v with c v = a 0, ∑ x : Fin n → α with ∀ j, c (x j) = Fin.tail a j,
          F (insert v (univ.image x)) := by
      simp only [sum_filter]
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : c v = a 0
      · rw [ite_eq_left hv]
        refine sum_congr rfl fun x _ => ?_
        have h2 : (∀ j, c ((Fin.consEquiv fun _ : Fin (n + 1) => α) (v, x) j) = a j) ↔
            ∀ j, c (x j) = Fin.tail a j := by
          rw [Fin.forall_fin_succ]
          exact and_iff_right hv
        have h3 : univ.image ((Fin.consEquiv fun _ : Fin (n + 1) => α) (v, x)) =
            insert v (univ.image x) := by
          rw [Fin.univ_succ, cons_eq_insert, image_insert, map_eq_image, image_image]
          rfl
        simp only [h2, h3]
      · rw [ite_eq_right hv]
        refine sum_eq_zero fun x _ => ite_eq_right fun h => hv (h 0)
    rw [hk', h1, Fin.prod_univ_succ]
    have h2 : (∏ j, #{v | c v = Fin.tail a j} : ℚ) * ∑ s ∈ setsOfType c k,
        ∑ v with c v = a 0, F (insert v s) ≤ #(setsOfType c k) *
          ∑ v with c v = a 0, ∑ x : Fin n → α with ∀ j, c (x j) = Fin.tail a j,
            F (insert v (univ.image x)) := by
      rw [sum_comm, mul_sum, mul_sum]
      exact sum_le_sum fun v _ => ih (Fin.tail a) fun s t hst => hF (insert_subset_insert v hst)
    have h3 := card_setsOfType_mul_sum_le c k (a 0) hF
    change (#{v | c v = a 0} * ∏ j, (#{v | c v = Fin.tail a j} : ℚ)) * _ ≤ _
    set T := setsOfType c k
    set T' := setsOfType c (Function.update k (a 0) (k (a 0) + 1)) with hT'
    set A₁ := ∑ s ∈ T, ∑ v with c v = a 0, F (insert v s)
    set A₂ := ∑ v with c v = a 0, ∑ x : Fin n → α with ∀ j, c (x j) = Fin.tail a j,
      F (insert v (univ.image x))
    rcases T.eq_empty_or_nonempty with h0 | hne
    · have h4 : T' = ∅ := by
        have h5 := card_setsOfType_mul_sum_le c k (a 0) (F := fun _ => -1) antitone_const
        by_contra h6
        obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.2 h6
        have h7 := mem_setsOfType.1 hs (a 0)
        rw [Function.update_self] at h7
        obtain ⟨v, hv⟩ := card_pos.1 (h7.trans_gt (Nat.succ_pos _))
        obtain ⟨hvs, hva⟩ := mem_filter.1 hv
        refine notMem_empty (s.erase v) (h0 ▸ mem_setsOfType.2 fun i => ?_)
        have h8 := mem_setsOfType.1 hs i
        rw [filter_erase]
        by_cases hi : i = a 0
        · subst hi
          rw [card_erase_of_mem hv, h7, Nat.add_sub_cancel]
        · rw [erase_eq_of_notMem fun h => hi ((mem_filter.1 h).2.symm.trans hva), h8,
            Function.update_of_ne hi]
      rw [h4]
      simp
    · have hT : (0 : ℚ) < #T := Nat.cast_pos.2 (card_pos.2 hne)
      refine le_of_mul_le_mul_left ?_ hT
      have h4 : (0 : ℚ) ≤ ∏ j, (#{v | c v = Fin.tail a j} : ℚ) :=
        prod_nonneg fun j _ => Nat.cast_nonneg _
      calc (#T : ℚ) * ((#{v | c v = a 0} * ∏ j, (#{v | c v = Fin.tail a j} : ℚ)) * ∑ s ∈ T', F s) =
            (∏ j, (#{v | c v = Fin.tail a j} : ℚ)) * (#T * #{v | c v = a 0} * ∑ s ∈ T', F s) := by
              ring
        _ ≤ (∏ j, (#{v | c v = Fin.tail a j} : ℚ)) * (#T' * A₁) := mul_le_mul_of_nonneg_left h3 h4
        _ = #T' * ((∏ j, (#{v | c v = Fin.tail a j} : ℚ)) * A₁) := by ring
        _ ≤ #T' * (#T * A₂) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ = #T * (#T' * A₂) := by ring

end TopComb
