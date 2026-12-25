module

public import Mathlib.Algebra.Order.Ring.GeomSum
public import TopComb.Combinatorics.ExchangeFamily

/-!
# Constructions of families of finite sets with an exchange property

The ground set `α` is divided into parts, the fibers of a map `p : α → ι`. A family of subsets of
`α` is defined by the numbers of elements in the parts. The constructions are due to K. Adiprasito,
S. Avvakumov and R. Karasev and to P. Frankl, J. Pach and D. Pálvölgyi (arXiv:2103.14358).

* `TopComb.oneLargePart p`: the sets with at most one element in all parts except for one. The
  family has the exchange property of Adiprasito, Avvakumov and Karasev. If the parts have at most
  `s` elements, then it has at most `t 2 ^ s (s + 1) ^ (t - 1)` members, where `t` is the number of
  parts.
* `TopComb.firstPartLarge p`: for ordered parts, the sets with at most one element in all parts
  after the first part that they meet. This shows that the bound for the size of the members in
  `TopComb.exists_mem_card_eq_round_sqrt` is best possible
  (`TopComb.exists_exchange_card_le_round_sqrt`).
* `TopComb.dyadicProfile p k`: the sets that have at least `i` elements in at most
  `2 ^ (k - 1 - i)` parts, `2 ≤ i ≤ k`. If the parts have at most `k` elements, then an element of
  the larger one of two disjoint members can be added to the smaller one. The members have at most
  `t + 2 ^ (k - 2)` elements.
-/

@[expose] public section

open Finset

namespace TopComb

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]

/-- The number of the elements of `A` in the part with index `x`. -/
def partCard (p : α → ι) (A : Finset α) (x : ι) : ℕ := #{a ∈ A | p a = x}

section PartCard

variable {p : α → ι} {A B : Finset α} {x : ι}

omit [DecidableEq α] [Fintype ι] in
theorem partCard_mono (h : A ⊆ B) (x : ι) : partCard p A x ≤ partCard p B x :=
  card_le_card (filter_subset_filter _ h)

omit [DecidableEq α] in
theorem sum_partCard (p : α → ι) (A : Finset α) : ∑ x, partCard p A x = #A :=
  (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm

omit [Fintype ι] in
theorem partCard_insert {b : α} (hb : b ∉ A) :
    partCard p (insert b A) x = partCard p A x + if p b = x then 1 else 0 := by
  unfold partCard
  rw [filter_insert]
  split_ifs with h
  · exact card_insert_of_notMem fun h' => hb (mem_filter.mp h').1
  · rfl

omit [Fintype ι] in
theorem partCard_add_partCard (h : Disjoint A B) :
    partCard p A x + partCard p B x = partCard p (A ∪ B) x := by
  unfold partCard
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

omit [DecidableEq α] [Fintype ι] in
theorem partCard_pos_iff : 0 < partCard p A x ↔ ∃ a ∈ A, p a = x := by
  simp [partCard, card_pos, Finset.Nonempty]

omit [DecidableEq α] [Fintype ι] in
theorem partCard_pos {a : α} (ha : a ∈ A) : 0 < partCard p A (p a) :=
  partCard_pos_iff.mpr ⟨a, ha, rfl⟩

omit [Fintype ι] in
theorem partCard_erase {a : α} (ha : a ∈ A) :
    partCard p (A.erase a) x + (if p a = x then 1 else 0) = partCard p A x := by
  rw [← partCard_insert (notMem_erase a A), insert_erase ha]

omit [DecidableEq α] [Fintype ι] in
theorem partCard_singleton_le (a : α) (x : ι) : partCard p {a} x ≤ 1 :=
  (card_le_card (filter_subset _ _)).trans (card_singleton a).le

end PartCard

variable [Fintype α]

/-! ### Sets with at most one element in all parts except for one -/

/-- The sets that have at most one element in all parts except for one. -/
def oneLargePart (p : α → ι) : Finset (Finset α) := {F | ∃ i, ∀ x, x ≠ i → partCard p F x ≤ 1}

omit [DecidableEq α] in
theorem mem_oneLargePart {p : α → ι} {F : Finset α} :
    F ∈ oneLargePart p ↔ ∃ i, ∀ x, x ≠ i → partCard p F x ≤ 1 := by simp [oneLargePart]

omit [DecidableEq α] in
theorem oneLargePart_isAtomicFamily [Nonempty ι] (p : α → ι) : IsAtomicFamily (oneLargePart p) :=
  ⟨mem_oneLargePart.mpr ⟨Classical.arbitrary ι, fun x _ => by simp [partCard]⟩, fun a =>
    mem_oneLargePart.mpr ⟨p a, fun x _ => partCard_singleton_le a x⟩⟩

omit [DecidableEq α] in
theorem oneLargePart_isLowerSet (p : α → ι) :
    IsLowerSet (oneLargePart p : Set (Finset α)) := fun A B hBA hA => by
  obtain ⟨i, hi⟩ := mem_oneLargePart.mp (mem_coe.mp hA)
  exact mem_coe.mpr (mem_oneLargePart.mpr ⟨i, fun x hx => (partCard_mono hBA x).trans (hi x hx)⟩)

/-- One half of the exchange property: `B` has at most one element in every part. -/
private theorem oneLargePart_exchange_of_le_one {p : α → ι} {A B : Finset α}
    (hA : A ∈ oneLargePart p) (hB : ∀ x, partCard p B x ≤ 1) (hA' : A.Nonempty) (hB' : B.Nonempty)
    (hAB : Disjoint A B) :
    ∃ a ∈ A, ∃ b ∈ B, insert a B ∈ oneLargePart p ∧ insert b (A.erase a) ∈ oneLargePart p := by
  obtain ⟨i, hi⟩ := mem_oneLargePart.mp hA
  obtain ⟨b, hb⟩ := hB'
  have hbA := disjoint_right.mp hAB hb
  have h1 : ∀ a ∈ A, insert a B ∈ oneLargePart p := fun a ha =>
    mem_oneLargePart.mpr ⟨p a, fun x hx => by
      rw [partCard_insert (disjoint_left.mp hAB ha), ite_eq_right hx.symm]
      exact hB x⟩
  by_cases h : ∃ a ∈ A, p a = p b
  · obtain ⟨a, ha, hab⟩ := h
    refine ⟨a, ha, b, hb, h1 a ha, mem_oneLargePart.mpr ⟨i, fun x hx => ?_⟩⟩
    rw [partCard_insert fun h => hbA (mem_of_mem_erase h), ← hab, partCard_erase ha]
    exact hi x hx
  · obtain ⟨a, ha⟩ := hA'
    refine ⟨a, ha, b, hb, h1 a ha, mem_oneLargePart.mpr ⟨i, fun x hx => ?_⟩⟩
    rw [partCard_insert fun h => hbA (mem_of_mem_erase h)]
    have h2 := partCard_mono (p := p) (erase_subset a A) x
    split_ifs with hbx
    · have h3 : partCard p A x = 0 := Nat.eq_zero_of_not_pos fun h' =>
        h (hbx ▸ partCard_pos_iff.mp h')
      omega
    · exact h2.trans (hi x hx)

theorem oneLargePart_hasSwapExchange (p : α → ι) : HasSwapExchange (oneLargePart p) := by
  intro A hA B hB hA' hB' hAB
  by_cases hB1 : ∀ x, partCard p B x ≤ 1
  · obtain ⟨a, ha, b, hb, h⟩ := oneLargePart_exchange_of_le_one hA hB1 hA' hB' hAB
    exact ⟨a, ha, b, hb, Or.inl h⟩
  by_cases hA1 : ∀ x, partCard p A x ≤ 1
  · obtain ⟨b, hb, a, ha, h⟩ := oneLargePart_exchange_of_le_one hB hA1 hB' hA' hAB.symm
    exact ⟨a, ha, b, hb, Or.inr h⟩
  push Not at hA1 hB1
  obtain ⟨i, hi⟩ := hA1
  obtain ⟨j, hj⟩ := hB1
  have hAi : ∀ x, x ≠ i → partCard p A x ≤ 1 := fun x hx => by
    obtain ⟨i', hi'⟩ := mem_oneLargePart.mp hA
    have : i = i' := by
      by_contra h
      exact absurd (hi' i h) (by omega)
    exact hi' x (this ▸ hx)
  have hBj : ∀ x, x ≠ j → partCard p B x ≤ 1 := fun x hx => by
    obtain ⟨j', hj'⟩ := mem_oneLargePart.mp hB
    have : j = j' := by
      by_contra h
      exact absurd (hj' j h) (by omega)
    exact hj' x (this ▸ hx)
  -- If `A` meets the large part of `B`, then an element of this part can be moved.
  have key : ∀ (A B : Finset α) (i j : ι), Disjoint A B → 1 < partCard p B j →
      (∀ x, x ≠ i → partCard p A x ≤ 1) → (∀ x, x ≠ j → partCard p B x ≤ 1) →
      0 < partCard p A j →
      ∃ a ∈ A, ∃ b ∈ B, insert a B ∈ oneLargePart p ∧ insert b (A.erase a) ∈ oneLargePart p := by
    intro A B i j hAB hj hAi hBj h
    obtain ⟨a, ha, haj⟩ := partCard_pos_iff.mp h
    obtain ⟨b, hb, hbj⟩ := partCard_pos_iff.mp (zero_lt_one.trans hj)
    refine ⟨a, ha, b, hb, mem_oneLargePart.mpr ⟨j, fun x hx => ?_⟩,
      mem_oneLargePart.mpr ⟨i, fun x hx => ?_⟩⟩
    · rw [partCard_insert (disjoint_left.mp hAB ha), haj, ite_eq_right hx.symm]
      exact hBj x hx
    · rw [partCard_insert fun h => disjoint_right.mp hAB hb (mem_of_mem_erase h), hbj, ← haj,
        partCard_erase ha]
      exact hAi x hx
  by_cases h1 : 0 < partCard p A j
  · obtain ⟨a, ha, b, hb, h⟩ := key A B i j hAB hj hAi hBj h1
    exact ⟨a, ha, b, hb, Or.inl h⟩
  by_cases h2 : 0 < partCard p B i
  · obtain ⟨b, hb, a, ha, h⟩ := key B A j i hAB.symm hi hBj hAi h2
    exact ⟨a, ha, b, hb, Or.inr h⟩
  obtain ⟨a, ha, hai⟩ := partCard_pos_iff.mp (zero_lt_one.trans hi)
  obtain ⟨b, hb, hbj⟩ := partCard_pos_iff.mp (zero_lt_one.trans hj)
  refine ⟨a, ha, b, hb, Or.inl ⟨mem_oneLargePart.mpr ⟨j, fun x hx => ?_⟩,
    mem_oneLargePart.mpr ⟨i, fun x hx => ?_⟩⟩⟩
  · rw [partCard_insert (disjoint_left.mp hAB ha), hai]
    split_ifs with h
    · subst h
      omega
    · exact hBj x hx
  · rw [partCard_insert fun h => disjoint_right.mp hAB hb (mem_of_mem_erase h), hbj]
    have h3 := partCard_mono (p := p) (erase_subset a A) x
    split_ifs with h
    · subst h
      omega
    · exact h3.trans (hAi x hx)

/-- The number of the sets with at most one element in all parts except for one. -/
theorem card_oneLargePart_le (p : α → ι) {s : ℕ} (hs : ∀ x, partCard p univ x ≤ s) :
    #(oneLargePart p) ≤ Fintype.card ι * (2 ^ s * (s + 1) ^ (Fintype.card ι - 1)) := by
  let P : ι → Finset α := fun x => {a | p a = x}
  have hP : ∀ x, #(P x) ≤ s := hs
  have h1 : oneLargePart p ⊆ univ.biUnion fun i => {F | ∀ x, x ≠ i → partCard p F x ≤ 1} :=
    fun F hF => by
      obtain ⟨i, hi⟩ := mem_oneLargePart.mp hF
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ _ fun i _ => ?_).trans_eq
    (by rw [card_univ]))
  -- A set is determined by its intersections with the parts.
  let T : ι → Finset (Finset α) := fun x =>
    if x = i then (P x).powerset else insert ∅ ((P x).image fun a => {a})
  have h2 : #({F | ∀ x, x ≠ i → partCard p F x ≤ 1} : Finset (Finset α)) ≤
      #(Fintype.piFinset T) := by
    refine card_le_card_of_injOn (fun F x => {a ∈ F | p a = x}) (fun F hF => ?_)
      fun F _ G _ hFG => ?_
    · refine mem_coe.mpr (Fintype.mem_piFinset.mpr fun x => ?_)
      by_cases hx : x = i
      · simp only [T, hx, ite_true, mem_powerset]
        exact filter_subset_filter _ (subset_univ F)
      · simp only [T, hx, ite_false]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((mem_filter.mp hF).2 x hx) with h | h
        · exact mem_insert.mpr (Or.inl (card_eq_zero.mp h))
        · obtain ⟨a, ha⟩ := card_eq_one.mp h
          have h3 : a ∈ ({a ∈ F | p a = x} : Finset α) := ha ▸ mem_singleton_self a
          exact mem_insert_of_mem (mem_image.mpr ⟨a, by simpa [P] using (mem_filter.mp h3).2,
            ha.symm⟩)
    · ext a
      have h3 := congrArg (a ∈ ·) (congrFun hFG (p a))
      simpa using h3
  refine h2.trans ?_
  rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ i)]
  refine Nat.mul_le_mul ?_ ?_
  · simp only [T, ite_true, card_powerset]
    exact Nat.pow_le_pow_right two_pos (hP i)
  · refine (prod_le_pow_card _ _ (s + 1) fun x hx => ?_).trans_eq
      (by rw [card_erase_of_mem (mem_univ i), card_univ])
    simp only [T, (mem_erase.mp hx).1, ite_false]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (hP x)))

/-! ### Sets with at most one element in all parts after the first one -/

/-- For ordered parts, the sets that have no elements before a part and at most one element in every
part after it. -/
def firstPartLarge {k : ℕ} (p : α → Fin k) : Finset (Finset α) :=
  {F | ∃ i, (∀ x < i, partCard p F x = 0) ∧ ∀ x > i, partCard p F x ≤ 1}

omit [DecidableEq α] in
theorem mem_firstPartLarge {k : ℕ} {p : α → Fin k} {F : Finset α} : F ∈ firstPartLarge p ↔
    ∃ i, (∀ x < i, partCard p F x = 0) ∧ ∀ x > i, partCard p F x ≤ 1 := by simp [firstPartLarge]

omit [DecidableEq α] in
theorem firstPartLarge_isAtomicFamily {k : ℕ} [NeZero k] (p : α → Fin k) :
    IsAtomicFamily (firstPartLarge p) :=
  ⟨mem_firstPartLarge.mpr ⟨0, fun x _ => by simp [partCard], fun x _ => by simp [partCard]⟩,
    fun a => mem_firstPartLarge.mpr ⟨p a, fun x hx => Nat.eq_zero_of_not_pos fun h => by
      obtain ⟨b, hb, hbx⟩ := partCard_pos_iff.mp h
      rw [mem_singleton.mp hb] at hbx
      exact hx.ne hbx.symm, fun x _ => partCard_singleton_le a x⟩⟩

omit [DecidableEq α] in
theorem firstPartLarge_isLowerSet {k : ℕ} (p : α → Fin k) :
    IsLowerSet (firstPartLarge p : Set (Finset α)) := fun A B hBA hA => by
  obtain ⟨i, hi, hi'⟩ := mem_firstPartLarge.mp (mem_coe.mp hA)
  exact mem_coe.mpr (mem_firstPartLarge.mpr
    ⟨i, fun x hx => Nat.eq_zero_of_le_zero ((partCard_mono hBA x).trans (hi x hx).le),
      fun x hx => (partCard_mono hBA x).trans (hi' x hx)⟩)

omit [DecidableEq α] in
/-- A nonempty member with the first part that it meets. -/
private theorem firstPartLarge_exists {k : ℕ} {p : α → Fin k} {F : Finset α}
    (hF : F ∈ firstPartLarge p) (hF' : F.Nonempty) : ∃ a ∈ F, (∀ x < p a, partCard p F x = 0) ∧
      ∀ x > p a, partCard p F x ≤ 1 := by
  obtain ⟨i, hi, hi'⟩ := mem_firstPartLarge.mp hF
  obtain ⟨a, ha, hmin⟩ := exists_min_image F p hF'
  refine ⟨a, ha, fun x hx => Nat.eq_zero_of_not_pos fun h => ?_, fun x hx => hi' x ?_⟩
  · obtain ⟨b, hb, rfl⟩ := partCard_pos_iff.mp h
    exact absurd (hmin b hb) (not_le.mpr hx)
  · refine lt_of_le_of_lt (not_lt.mp fun h => ?_) hx
    exact (partCard_pos (p := p) ha).ne' (hi _ h)

/-- One half of the exchange property. -/
private theorem firstPartLarge_exchange {k : ℕ} {p : α → Fin k} {A B : Finset α}
    (hAB : Disjoint A B) {a b : α} (hb : b ∈ B) (hab : p a ≤ p b)
    (ha1 : ∀ x < p a, partCard p A x = 0) (ha2 : ∀ x > p a, partCard p A x ≤ 1)
    (hb1 : ∀ x < p b, partCard p B x = 0) (hb2 : ∀ x > p b, partCard p B x ≤ 1) :
    (∃ a ∈ A, insert a B ∈ firstPartLarge p) ∨ ∃ b ∈ B, insert b A ∈ firstPartLarge p := by
  by_cases h : ∃ c ∈ A, p c = p b
  · obtain ⟨c, hc, hcb⟩ := h
    refine Or.inl ⟨c, hc, mem_firstPartLarge.mpr ⟨p b, fun x hx => ?_, fun x hx => ?_⟩⟩
    · rw [partCard_insert (disjoint_left.mp hAB hc), hcb, ite_eq_right hx.ne', hb1 x hx]
    · rw [partCard_insert (disjoint_left.mp hAB hc), hcb, ite_eq_right hx.ne]
      exact hb2 x hx
  · refine Or.inr ⟨b, hb, mem_firstPartLarge.mpr ⟨p a, fun x hx => ?_, fun x hx => ?_⟩⟩
    · rw [partCard_insert (disjoint_right.mp hAB hb), ite_eq_right (hx.trans_le hab).ne', ha1 x hx]
    · rw [partCard_insert (disjoint_right.mp hAB hb)]
      split_ifs with hbx
      · rw [Nat.eq_zero_of_not_pos fun h' => h (hbx ▸ partCard_pos_iff.mp h')]
      · exact ha2 x hx

theorem firstPartLarge_hasExchange {k : ℕ} (p : α → Fin k) : HasExchange (firstPartLarge p) := by
  intro A hA B hB hA' hB' hAB
  obtain ⟨a, ha, ha1, ha2⟩ := firstPartLarge_exists hA hA'
  obtain ⟨b, hb, hb1, hb2⟩ := firstPartLarge_exists hB hB'
  rcases le_total (p a) (p b) with h | h
  · exact firstPartLarge_exchange hAB hb h ha1 ha2 hb1 hb2
  · exact (firstPartLarge_exchange hAB.symm ha h hb1 hb2 ha1 ha2).symm

omit [DecidableEq α] in
theorem card_le_of_mem_firstPartLarge {k : ℕ} {p : α → Fin k}
    (hp : ∀ x, partCard p univ x ≤ x.val + 1) {F : Finset α} (hF : F ∈ firstPartLarge p) :
    #F ≤ k := by
  obtain ⟨i, hi, hi'⟩ := mem_firstPartLarge.mp hF
  rw [← sum_partCard p F]
  calc ∑ x, partCard p F x
      ≤ ∑ x : Fin k, ((if x = i then i.val else 0) + if i ≤ x then 1 else 0) := by
        refine sum_le_sum fun x _ => ?_
        rcases lt_trichotomy x i with h | h | h
        · rw [hi x h]
          exact Nat.zero_le _
        · subst h
          simpa using (partCard_mono (subset_univ F) x).trans (hp x)
        · simpa [h.ne', h.le] using hi' x h
    _ = i.val + (k - i.val) := by
        rw [sum_add_distrib, sum_ite_eq' univ i, ← card_filter, filter_le_eq_Ici, Fin.card_Ici]
        simp
    _ = k := by have := i.isLt; omega

/-- **The bound for the size of the members is best possible**, Theorem 1 (ii) of P. Frankl, J. Pach
and D. Pálvölgyi, *Exchange properties of finite set-systems* (2021), arXiv:2103.14358: for every
`n ≥ 1` there is an atomic downward closed family of subsets of a set with `n` elements with the
exchange property such that no member has more than `⌊√(2n)⌉` elements. -/
theorem exists_exchange_card_le_round_sqrt {n : ℕ} (hn : 1 ≤ n) :
    ∃ 𝓕 : Finset (Finset (Fin n)), IsAtomicFamily 𝓕 ∧ IsLowerSet (𝓕 : Set (Finset (Fin n))) ∧
      HasExchange 𝓕 ∧ ∀ F ∈ 𝓕, (#F : ℤ) ≤ round √(2 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ √(2 * n : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * n by linarith)
  have h1 : 1 ≤ round √(2 * n : ℝ) := by
    rw [round_eq, Int.le_floor]
    push_cast
    linarith
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans h1)
  have hk1 : 1 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  have h2 : √(2 * n : ℝ) ≤ k + 1 / 2 := by
    have h3 := abs_le.mp (abs_sub_round √(2 * n : ℝ))
    rw [hk, Int.cast_natCast] at h3
    linarith [h3.2]
  have h3 : n ≤ ∑ x : Fin k, (x.val + 1) := by
    have h4 : (∑ x : Fin k, (x.val + 1)) * 2 = k * (k + 1) := by
      have h5 := sum_range_id_mul_two (k + 1)
      rw [sum_range_succ', add_zero, Nat.add_sub_cancel] at h5
      rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) k, h5, mul_comm]
    have h5 : (2 * n : ℝ) < (k * (k + 1) + 1 : ℕ) := by
      push_cast
      nlinarith [Real.sqrt_nonneg (2 * n : ℝ)]
    have h6 : 2 * n < k * (k + 1) + 1 := by exact_mod_cast h5
    omega
  -- The parts have `1, 2, …, k` elements.
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n)
    (β := Σ x : Fin k, Fin (x.val + 1)) (by simpa using h3)
  have hp : ∀ x, partCard (fun a => (f a).1) univ x ≤ x.val + 1 := fun x => by
    have h7 := Finset.card_le_card_of_injOn (s := ({a | (f a).1 = x} : Finset (Fin n)))
      (t := univ.map ⟨fun j : Fin (x.val + 1) => (⟨x, j⟩ : Σ x : Fin k, Fin (x.val + 1)),
        fun i j h => by simpa using h⟩) f (fun a ha => by
          obtain rfl := (mem_filter.mp ha).2
          exact mem_coe.mpr (mem_map.mpr ⟨(f a).2, mem_univ _, rfl⟩)) f.injective.injOn
    simpa [partCard] using h7
  exact ⟨_, firstPartLarge_isAtomicFamily _, firstPartLarge_isLowerSet _,
    firstPartLarge_hasExchange _, fun F hF => by
      rw [hk]
      exact_mod_cast card_le_of_mem_firstPartLarge hp hF⟩

/-! ### Sets with a dyadic profile -/

/-- The number of the parts with at least `i` elements, for a function `c` that gives the number of
elements in every part. -/
def levelCard (c : ι → ℕ) (i : ℕ) : ℕ := #{x | i ≤ c x}

omit [DecidableEq ι] in
theorem levelCard_anti (c : ι → ℕ) {i j : ℕ} (h : i ≤ j) : levelCard c j ≤ levelCard c i :=
  card_le_card fun _ hx => mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hx).2⟩

omit [DecidableEq ι] in
theorem sum_levelCard (c : ι → ℕ) {k : ℕ} (hc : ∀ x, c x ≤ k) :
    ∑ i ∈ Ico 1 (k + 1), levelCard c i = ∑ x, c x := by
  simp only [levelCard, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter]
  have h : ({i ∈ Ico 1 (k + 1) | i ≤ c x} : Finset ℕ) = Ico 1 (c x + 1) := by
    ext i
    have := hc x
    simp only [mem_filter, mem_Ico]
    omega
  rw [h, Nat.card_Ico, Nat.add_sub_cancel]

private theorem sum_two_pow_lt {r k : ℕ} (h : r ≤ k) :
    ∑ i ∈ Ico (r + 1) k, 2 ^ (k - 1 - i) < 2 ^ (k - 1 - r) := by
  rcases h.eq_or_lt with rfl | h
  · simp
  obtain ⟨d, rfl⟩ : ∃ d, k = r + 1 + d := ⟨k - (r + 1), by omega⟩
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, show r + 1 + d - 1 - r = d by omega]
  have h1 : ∑ i ∈ range d, 2 ^ (r + 1 + d - 1 - (r + 1 + i)) = ∑ i ∈ range d, 2 ^ (d - 1 - i) :=
    sum_congr rfl fun i _ => by congr 1; omega
  rw [h1, sum_range_reflect (fun i => 2 ^ i) d]
  exact Nat.geomSum_lt le_rfl fun i hi => mem_range.mp hi

/-- The comparison of two profiles. Let `a x` and `b x` be the numbers of the elements of two
disjoint sets in the parts with at most `k` elements, such that at most `2 ^ (k - 1 - i)` parts have
at least `i` elements of the second set, `2 ≤ i ≤ k`. If this bound for the first set is attained
for `i = a x + 1 ≥ 2` for all parts with elements of the second set, and there is such a part, then
the first set has more elements. -/
theorem sum_lt_sum_of_saturated {a b : ι → ℕ} {k : ℕ} (hab : ∀ x, a x + b x ≤ k)
    (hb : ∀ i, 2 ≤ i → i ≤ k → levelCard b i ≤ 2 ^ (k - 1 - i))
    (ha : ∀ x, 0 < b x → 1 ≤ a x ∧ levelCard a (a x + 1) = 2 ^ (k - 1 - (a x + 1)))
    (hne : ∃ x, 0 < b x) : ∑ x, b x < ∑ x, a x := by
  classical
  obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image ({x | 0 < b x} : Finset ι) a
    (by obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa using hx⟩)
  have hx₀b : 0 < b x₀ := by simpa using hx₀
  obtain ⟨j, hj⟩ : ∃ j, j = a x₀ := ⟨_, rfl⟩
  have hj1 : 1 ≤ j := hj ▸ (ha x₀ hx₀b).1
  let Q : ℕ → Prop := fun i => ∃ x, 0 < b x ∧ a x + 1 = i
  have hQk : ∀ i, Q i → i ≤ k := by
    rintro i ⟨x, hx, rfl⟩
    have := hab x
    omega
  -- The last index `r` of the interval of saturated indices that begins with `j + 1`.
  have hex : ∃ i, j < i ∧ ¬ Q i := ⟨max (j + 1) (k + 1), by omega, fun h => by
    have := hQk _ h
    omega⟩
  obtain ⟨hm1, hm2⟩ := Nat.find_spec hex
  have hm3 : ∀ i, j < i → i < Nat.find hex → Q i := fun i h1 h2 => by
    have h3 := Nat.find_min hex h2
    push Not at h3
    exact h3 h1
  obtain ⟨r, hr⟩ : ∃ r, Nat.find hex = r + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hr] at hm1 hm2 hm3
  have hjr : j < r := by
    refine lt_of_le_of_ne (by omega) fun h => hm2 ?_
    exact ⟨x₀, hx₀b, by omega⟩
  have hrk : r ≤ k := hQk r (hm3 r hjr (by omega))
  have hsat : ∀ i, j < i → i ≤ r → levelCard a i = 2 ^ (k - 1 - i) := fun i h1 h2 => by
    obtain ⟨x, hx, rfl⟩ := hm3 i h1 (by omega)
    exact (ha x hx).2
  -- No part with elements of the second set has exactly `r` elements of the first one.
  have hcount : levelCard b 1 + levelCard a r ≤ levelCard a j + levelCard a (r + 1) := by
    have h1 : levelCard a r = levelCard a (r + 1) + #{x | a x = r} := by
      unfold levelCard
      rw [← card_union_of_disjoint (disjoint_filter.mpr fun x _ h1 h2 => by omega)]
      congr 1
      ext x
      simp only [mem_filter, mem_union, mem_univ, true_and]
      omega
    have h2 : #{x | 0 < b x} + #{x | a x = r} ≤ levelCard a j := by
      unfold levelCard
      rw [← card_union_of_disjoint (disjoint_filter.mpr fun x _ h1 h2 => hm2 ⟨x, h1, by omega⟩)]
      refine card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hx with hx | hx
      · exact hj ▸ hmin x hx
      · have := (mem_filter.mp hx).2
        omega
    have h3 : levelCard b 1 = #{x | 0 < b x} := rfl
    omega
  have hbk : levelCard b k = 0 := by
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x _ hx => ?_)
    have h1 := hab x
    have h2 := ha x (by omega)
    omega
  have hak : levelCard a (k + 1) = 0 := by
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x _ hx => ?_)
    have h1 := hab x
    omega
  -- The comparison for every `i`.
  have hterm : ∀ i ∈ Ico 1 (k + 1), levelCard b i + (if i = j then levelCard a r else 0) +
      (if i = r + 1 then levelCard a (r + 1) else 0) ≤ levelCard a i +
        (if i = j then levelCard a (r + 1) else 0) +
          if i ∈ Ico (r + 1) k then 2 ^ (k - 1 - i) else 0 := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Ico.mp hi
    have h1 := levelCard_anti b hi1
    rcases lt_trichotomy i j with h | h | h
    · have h2 := levelCard_anti a h.le
      have h3 : levelCard a (r + 1) ≤ levelCard a r := levelCard_anti a (Nat.le_succ r)
      rw [ite_eq_right h.ne, ite_eq_right (by omega), ite_eq_right h.ne]
      omega
    · subst h
      rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
      omega
    · rw [ite_eq_right h.ne', ite_eq_right h.ne']
      have h2 := hb i (by omega) (by omega)
      rcases Nat.lt_or_ge r i with h3 | h3
      · by_cases h4 : i = r + 1
        · subst h4
          rw [ite_eq_left rfl]
          split_ifs with h5
          · omega
          · obtain rfl : r + 1 = k := by
              simp only [mem_Ico, le_refl, true_and] at h5
              omega
            omega
        · rw [ite_eq_right h4]
          split_ifs with h5
          · omega
          · obtain rfl : i = k := by
              simp only [mem_Ico] at h5
              omega
            omega
      · rw [ite_eq_right (by omega), hsat i h h3]
        omega
  have hsum := sum_le_sum hterm
  simp only [sum_add_distrib, sum_ite_eq'] at hsum
  rw [sum_levelCard b fun x => by have := hab x; omega,
    sum_levelCard a fun x => by have := hab x; omega,
    ite_eq_left (mem_Ico.mpr ⟨hj1, by omega⟩), ite_eq_left (mem_Ico.mpr ⟨hj1, by omega⟩)] at hsum
  have h1 : ∑ i ∈ Ico 1 (k + 1), (if i ∈ Ico (r + 1) k then 2 ^ (k - 1 - i) else 0) =
      ∑ i ∈ Ico (r + 1) k, 2 ^ (k - 1 - i) := by
    rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_filter, mem_Ico]
    omega
  have h2 := sum_two_pow_lt hrk
  rw [← hsat r hjr le_rfl] at h2
  rw [h1] at hsum
  split_ifs at hsum with h3
  · omega
  · have h4 : levelCard a (r + 1) = 0 := by
      have : r = k := by
        simp only [mem_Ico] at h3
        omega
      rw [this, hak]
    omega

open Classical in
/-- The sets that have at least `i` elements in at most `2 ^ (k - 1 - i)` parts for `2 ≤ i < k` and
at least `k` elements in at most one part. -/
noncomputable def dyadicProfile (p : α → ι) (k : ℕ) : Finset (Finset α) :=
  {F | ∀ i ∈ Icc 2 k, levelCard (partCard p F) i ≤ 2 ^ (k - 1 - i)}

omit [DecidableEq α] in
theorem mem_dyadicProfile {p : α → ι} {k : ℕ} {F : Finset α} : F ∈ dyadicProfile p k ↔
    ∀ i, 2 ≤ i → i ≤ k → levelCard (partCard p F) i ≤ 2 ^ (k - 1 - i) := by
  simp [dyadicProfile]

omit [DecidableEq α] in
theorem dyadicProfile_isAtomicFamily (p : α → ι) (k : ℕ) : IsAtomicFamily (dyadicProfile p k) := by
  have h : ∀ F : Finset α, (∀ x, partCard p F x ≤ 1) → F ∈ dyadicProfile p k := fun F hF =>
    mem_dyadicProfile.mpr fun i hi _ => by
      have h1 : levelCard (partCard p F) i = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x _ hx => by have := hF x; omega)
      exact h1.le.trans (Nat.zero_le _)
  exact ⟨h _ fun x => by simp [partCard], fun a => h _ fun x => partCard_singleton_le a x⟩

omit [DecidableEq α] in
theorem dyadicProfile_isLowerSet (p : α → ι) (k : ℕ) :
    IsLowerSet (dyadicProfile p k : Set (Finset α)) := fun _ _ hBA hA =>
  mem_coe.mpr <| mem_dyadicProfile.mpr fun i h1 h2 => le_trans
    (card_le_card fun x hx => mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp hx).2.trans (partCard_mono hBA x)⟩)
    (mem_dyadicProfile.mp (mem_coe.mp hA) i h1 h2)

/-- If the parts have at most `k` elements, then an element of the second one of two disjoint
members can be added to the first one, unless the first one has more elements. -/
theorem dyadicProfile_exchange {p : α → ι} {k : ℕ} (hp : ∀ x, partCard p univ x ≤ k)
    {A B : Finset α} (hA : A ∈ dyadicProfile p k) (hB : B ∈ dyadicProfile p k) (hB' : B.Nonempty)
    (hAB : Disjoint A B) (hc : #A ≤ #B) : ∃ b ∈ B, insert b A ∈ dyadicProfile p k := by
  by_contra! hcon
  rw [← sum_partCard p A, ← sum_partCard p B] at hc
  refine absurd hc (not_le.mpr (sum_lt_sum_of_saturated (k := k) (fun x => ?_)
    (mem_dyadicProfile.mp hB) (fun x hx => ?_) ?_))
  · rw [partCard_add_partCard hAB]
    exact (partCard_mono (subset_univ _) x).trans (hp x)
  · obtain ⟨b, hb, rfl⟩ := partCard_pos_iff.mp hx
    have hbA := disjoint_right.mp hAB hb
    have h1 := hcon b hb
    rw [mem_dyadicProfile] at h1
    push Not at h1
    obtain ⟨i, hi1, hi2, hi3⟩ := h1
    have hiA := mem_dyadicProfile.mp hA i hi1 hi2
    -- Only the index `partCard p A (p b) + 1` is changed.
    by_cases h : i = partCard p A (p b) + 1
    · have h2 : levelCard (partCard p (insert b A)) i ≤ levelCard (partCard p A) i + 1 := by
        refine (card_le_card fun x hx => ?_).trans (card_insert_le (p b) _)
        by_cases hxb : p b = x
        · exact mem_insert.mpr (Or.inl hxb.symm)
        · have h3 := (mem_filter.mp hx).2
          rw [partCard_insert hbA, ite_eq_right hxb, add_zero] at h3
          exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h3⟩)
      subst h
      exact ⟨by omega, by omega⟩
    · refine absurd hi3 (not_lt.mpr (le_trans (card_le_card fun x hx => ?_) hiA))
      have h3 := (mem_filter.mp hx).2
      rw [partCard_insert hbA] at h3
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      split_ifs at h3 with hxb
      · subst hxb
        omega
      · exact h3
  · obtain ⟨b, hb⟩ := hB'
    exact ⟨p b, partCard_pos hb⟩

omit [DecidableEq α] in
theorem card_le_of_mem_dyadicProfile {p : α → ι} {k : ℕ} (hk : 2 ≤ k)
    (hp : ∀ x, partCard p univ x ≤ k) {F : Finset α} (hF : F ∈ dyadicProfile p k) :
    #F ≤ Fintype.card ι + 2 ^ (k - 2) := by
  rw [← sum_partCard p F, ← sum_levelCard (partCard p F) (k := k) fun x =>
    (partCard_mono (subset_univ _) x).trans (hp x), sum_eq_sum_Ico_succ_bot (by omega)]
  refine Nat.add_le_add (card_le_univ _) ?_
  have h1 : ∑ i ∈ Ico 2 k, 2 ^ (k - 1 - i) < 2 ^ (k - 1 - 1) :=
    sum_two_pow_lt (show 1 ≤ k by omega)
  rw [sum_Ico_succ_top hk]
  have h2 : ∑ i ∈ Ico 2 k, levelCard (partCard p F) i ≤ ∑ i ∈ Ico 2 k, 2 ^ (k - 1 - i) :=
    sum_le_sum fun i hi => mem_dyadicProfile.mp hF i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2.le
  have h3 := mem_dyadicProfile.mp hF k hk le_rfl
  rw [show k - 1 - k = 0 by omega, pow_zero] at h3
  rw [show k - 1 - 1 = k - 2 by omega] at h1
  omega

/-- A partition of a set with `n ≤ t s` elements into `t` parts with at most `s` elements. -/
theorem exists_partCard_le {n s t : ℕ} (h : n ≤ t * s) :
    ∃ p : Fin n → Fin t, ∀ x, partCard p univ x ≤ s := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := Fin t × Fin s)
    (by simpa using h)
  refine ⟨fun a => (f a).1, fun x => ?_⟩
  have h1 := card_le_card_of_injOn (s := ({a | (f a).1 = x} : Finset (Fin n)))
    (t := (univ : Finset (Fin s))) (fun a => (f a).2) (fun _ _ => mem_coe.mpr (mem_univ _))
    fun a ha b hb hab => f.injective
      (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab)
  simpa [partCard] using h1

/-- **A family with the stronger exchange property and small members**, a finite form of Theorem 3
of P. Frankl, J. Pach and D. Pálvölgyi (2021), arXiv:2103.14358: if `n ≤ t k`, `k ≥ 2`, then there
is an atomic downward closed family of subsets of a set with `n` elements such that for any two
disjoint members `A`, `B` with `|A| ≤ |B|`, `B ≠ ∅`, an element of `B` can be added to `A`, and such
that all members have at most `t + 2 ^ (k - 2)` elements. -/
theorem exists_strongExchange_card_le {n k t : ℕ} (hk : 2 ≤ k) (h : n ≤ t * k) :
    ∃ 𝓕 : Finset (Finset (Fin n)), IsAtomicFamily 𝓕 ∧ IsLowerSet (𝓕 : Set (Finset (Fin n))) ∧
      (∀ A ∈ 𝓕, ∀ B ∈ 𝓕, B.Nonempty → Disjoint A B → #A ≤ #B → ∃ b ∈ B, insert b A ∈ 𝓕) ∧
      ∀ F ∈ 𝓕, #F ≤ t + 2 ^ (k - 2) := by
  obtain ⟨p, hp⟩ := exists_partCard_le h
  exact ⟨dyadicProfile p k, dyadicProfile_isAtomicFamily p k, dyadicProfile_isLowerSet p k,
    fun A hA B hB hB' hAB hc => dyadicProfile_exchange hp hA hB hB' hAB hc, fun F hF => by
      simpa using card_le_of_mem_dyadicProfile hk hp hF⟩

/-- **A small family with the exchange property of Adiprasito, Avvakumov and Karasev**: if
`n ≤ t s`, `t ≥ 1`, then there is an atomic downward closed family with this property of at most
`t 2 ^ s (s + 1) ^ (t - 1)` subsets of a set with `n` elements. -/
theorem exists_swapExchange_card_le {n s t : ℕ} (ht : 1 ≤ t) (h : n ≤ t * s) :
    ∃ 𝓕 : Finset (Finset (Fin n)), IsAtomicFamily 𝓕 ∧ IsLowerSet (𝓕 : Set (Finset (Fin n))) ∧
      HasSwapExchange 𝓕 ∧ #𝓕 ≤ t * (2 ^ s * (s + 1) ^ (t - 1)) := by
  obtain ⟨p, hp⟩ := exists_partCard_le h
  have : NeZero t := ⟨by omega⟩
  exact ⟨oneLargePart p, oneLargePart_isAtomicFamily p, oneLargePart_isLowerSet p,
    oneLargePart_hasSwapExchange p, by simpa using card_oneLargePart_le p hp⟩

end TopComb
