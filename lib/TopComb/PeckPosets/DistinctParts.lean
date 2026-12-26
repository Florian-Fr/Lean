module

public import TopComb.PeckPosets.SlTwo
public import Mathlib.Order.Grade
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The poset of partitions into distinct parts

The poset `M(n)` consists of the subsets of `{1, …, n}`, written as decreasing sequences. For
`S = {a₁ > a₂ > ⋯ > a_s}` and `T = {b₁ > b₂ > ⋯ > b_t}` let `S ≤ T` if `s ≤ t` and `aᵢ ≤ bᵢ` for
`i ≤ s`. The rank of a set is the sum of its elements.

* `TopComb.PeckPosets.DistinctParts n`: the poset. The element `i` of `Fin n` stands for the number
  `i + 1`. The order is defined by the numbers of elements above each threshold;
  `TopComb.PeckPosets.DistinctParts.ofParts_image_le_iff` is the comparison of the decreasing
  sequences.
* `TopComb.PeckPosets.DistinctParts.rank`: the sum of the elements. The poset is graded by it
  (`rank_eq_of_covBy`), with least element `∅` of rank `0` and greatest element `{1, …, n}` of rank
  `binom (n + 1) 2`.
* `TopComb.PeckPosets.DistinctParts.isSlTwoPair`: a representation of `sl₂` on `M(n)`. The raising
  operator is the sum of the operators that replace `i` by `i + 1` or insert the element `1`.
* `TopComb.PeckPosets.DistinctParts.isPeck`: `M(n)` is rank-symmetric, rank-unimodal and strongly
  Sperner. This is a theorem of R. P. Stanley, *Weyl groups, the hard Lefschetz theorem, and the
  Sperner property* (1980); the elementary proof is due to R. A. Proctor, *Representations of
  `sl(2, ℂ)` on posets and the Sperner property* (1982).

For the commutator, a set is a sequence of `n` signs, and the operators that insert or remove one
element commute for different elements.
-/

@[expose] public section

open Finset

namespace TopComb.PeckPosets

/-- The elements of the poset `M(n)`: the subsets of `{1, …, n}`, or the partitions into distinct
parts of size at most `n`. The element `i` of `Fin n` stands for the part `i + 1`. -/
@[ext]
structure DistinctParts (n : ℕ) where
  /-- The partition with the given set of parts. -/
  ofParts ::
  /-- The set of parts, each reduced by one. -/
  parts : Finset (Fin n)
  deriving DecidableEq

namespace DistinctParts

variable {n : ℕ}

/-- The elements of `M(n)` are the subsets of `Fin n`. -/
@[simps]
def equivFinset (n : ℕ) : DistinctParts n ≃ Finset (Fin n) where
  toFun := parts
  invFun := ofParts
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (DistinctParts n) := Fintype.ofEquiv _ (equivFinset n).symm

/-- The number of parts of index at least `j`. -/
def count (S : DistinctParts n) (j : ℕ) : ℕ := (S.parts.filter fun i => j ≤ i.val).card

theorem count_eq_sum (S : DistinctParts n) (j : ℕ) :
    S.count j = ∑ i ∈ S.parts, if j ≤ i.val then 1 else 0 := by
  rw [count, card_filter]

theorem count_eq_add (S : DistinctParts n) (i : Fin n) :
    S.count i = S.count (i + 1) + if i ∈ S.parts then 1 else 0 := by
  have h : ∀ j : Fin n, (if i.val ≤ j.val then 1 else 0) =
      (if i.val + 1 ≤ j.val then 1 else 0) + if i = j then 1 else 0 := by
    intro j
    have := @Fin.ext_iff n i j
    split_ifs <;> omega
  rw [count_eq_sum, count_eq_sum, sum_congr rfl fun j _ => h j, sum_add_distrib, sum_ite_eq]

theorem count_injective : Function.Injective (count : DistinctParts n → ℕ → ℕ) := by
  intro S T h
  ext i
  have h1 := S.count_eq_add i
  have h2 := T.count_eq_add i
  rw [h] at h1
  by_cases h3 : i ∈ S.parts <;> by_cases h4 : i ∈ T.parts <;> simp_all

/-- The order of `M(n)`: `S ≤ T` if above every threshold `T` has at least as many elements as
`S`. -/
instance : PartialOrder (DistinctParts n) := PartialOrder.lift count count_injective

theorem le_def {S T : DistinctParts n} : S ≤ T ↔ ∀ j, S.count j ≤ T.count j := Iff.rfl

theorem count_eq_zero (S : DistinctParts n) {j : ℕ} (hj : n ≤ j) : S.count j = 0 := by
  rw [count, card_eq_zero, filter_eq_empty_iff]
  intro i _
  omega

/-- **The order as a comparison of decreasing sequences.** If `S` consists of `a₁ > ⋯ > a_s` and
`T` of `b₁ > ⋯ > b_t`, then `S ≤ T` if and only if `s ≤ t` and `aᵢ ≤ bᵢ` for all `i ≤ s`. -/
theorem ofParts_image_le_iff {s t : ℕ} {a : Fin s → Fin n} {b : Fin t → Fin n} (ha : StrictAnti a)
    (hb : StrictAnti b) :
    ofParts (univ.image a) ≤ ofParts (univ.image b) ↔ ∃ h : s ≤ t, ∀ i, a i ≤ b (Fin.castLE h i) :=
    by
  have key : ∀ {m : ℕ} {c : Fin m → Fin n}, StrictAnti c → ∀ j,
      count (ofParts (univ.image c)) j = (univ.filter fun i => j ≤ (c i).val).card := by
    intro m c hc j
    rw [count, filter_image, card_image_of_injective _ hc.injective]
  rw [le_def]
  constructor
  · intro h
    have hst : s ≤ t := by
      have h0 := h 0
      rw [key ha, key hb] at h0
      simpa using h0
    refine ⟨hst, fun i => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have h1 := h (a i)
    rw [key ha, key hb] at h1
    have h2 : (Finset.Iic i).card ≤ (univ.filter fun k => (a i).val ≤ (a k).val).card :=
      card_le_card fun k hk => mem_filter.2 ⟨mem_univ _, ha.antitone (Finset.mem_Iic.1 hk)⟩
    have h3 : (univ.filter fun k => (a i).val ≤ (b k).val).card ≤
        (Finset.Iio (Fin.castLE hst i)).card := by
      refine card_le_card fun k hk => Finset.mem_Iio.2 ?_
      by_contra hk'
      have h4 : b k ≤ b (Fin.castLE hst i) := hb.antitone (not_lt.1 hk')
      have h5 : a i ≤ b k := (mem_filter.1 hk).2
      exact absurd (h5.trans h4) (not_le.2 hlt)
    rw [Fin.card_Iic] at h2
    rw [Fin.card_Iio, Fin.val_castLE] at h3
    omega
  · rintro ⟨hst, h⟩ j
    rw [key ha, key hb]
    refine card_le_card_of_injOn (Fin.castLE hst) (fun i hi => ?_)
      (Fin.castLE_injective hst).injOn
    have h1 : j ≤ (a i).val := by simpa using hi
    have h2 : (a i).val ≤ (b (Fin.castLE hst i)).val := h i
    simpa using h1.trans h2

/-! ### The rank -/

/-- The rank of a subset of `{1, …, n}` in `M(n)`: the sum of its elements. -/
def rank (S : DistinctParts n) : ℕ := ∑ i ∈ S.parts, (i.val + 1)

/-- The set `T` arises from `S` if the element `1` is inserted, or if an element `i` is replaced by
`i + 1`. -/
def IsRaise (S T : DistinctParts n) : Prop :=
  (∃ i : Fin n, i.val = 0 ∧ i ∉ S.parts ∧ T.parts = insert i S.parts) ∨
    ∃ i j : Fin n, j.val = i.val + 1 ∧ i ∈ S.parts ∧ j ∉ S.parts ∧
      T.parts = insert j (S.parts.erase i)

/-- The sum of a function over the parts after a raise. -/
theorem IsRaise.sum_eq {R : Type*} [AddCommGroup R] {S T : DistinctParts n} (h : IsRaise S T)
    (g : Fin n → R) :
    (∃ i : Fin n, i.val = 0 ∧ ∑ k ∈ T.parts, g k = ∑ k ∈ S.parts, g k + g i) ∨
      ∃ i j : Fin n, j.val = i.val + 1 ∧
        ∑ k ∈ T.parts, g k = ∑ k ∈ S.parts, g k + (g j - g i) := by
  rcases h with ⟨i, hi, hiS, hT⟩ | ⟨i, j, hij, hi, hj, hT⟩
  · refine Or.inl ⟨i, hi, ?_⟩
    rw [hT, sum_insert hiS, add_comm]
  · refine Or.inr ⟨i, j, hij, ?_⟩
    rw [hT, sum_insert fun h => hj (mem_of_mem_erase h), ← add_sum_erase _ g hi]
    abel

theorem IsRaise.rank_eq {S T : DistinctParts n} (h : IsRaise S T) : T.rank = S.rank + 1 := by
  have h1 := h.sum_eq fun i => ((i.val : ℤ) + 1)
  have h2 : ∀ U : DistinctParts n, (U.rank : ℤ) = ∑ i ∈ U.parts, ((i.val : ℤ) + 1) := by
    intro U
    simp [rank]
  rw [← h2, ← h2] at h1
  rcases h1 with ⟨i, hi, h1⟩ | ⟨i, j, hij, h1⟩ <;> omega

/-- A raise increases exactly one of the numbers that define the order. -/
theorem IsRaise.exists_count_eq {S T : DistinctParts n} (h : IsRaise S T) :
    ∃ m, ∀ x, T.count x = S.count x + if x = m then 1 else 0 := by
  have key : ∀ x, ((T.count x : ℤ) = ∑ i ∈ T.parts, if x ≤ i.val then 1 else 0) ∧
      ((S.count x : ℤ) = ∑ i ∈ S.parts, if x ≤ i.val then 1 else 0) := by
    intro x
    rw [count_eq_sum, count_eq_sum]
    push_cast
    exact ⟨rfl, rfl⟩
  rcases h with ⟨i, hi, hiS, hT⟩ | ⟨i, j, hij, hi, hj, hT⟩
  · refine ⟨0, fun x => ?_⟩
    obtain ⟨h1, h2⟩ := key x
    rw [hT, sum_insert hiS, ← h2] at h1
    split_ifs at h1 ⊢ <;> omega
  · refine ⟨j, fun x => ?_⟩
    obtain ⟨h1, h2⟩ := key x
    rw [← add_sum_erase _ _ hi] at h2
    rw [hT, sum_insert fun h => hj (mem_of_mem_erase h)] at h1
    split_ifs at h1 h2 ⊢ <;> omega

theorem IsRaise.lt {S T : DistinctParts n} (h : IsRaise S T) : S < T := by
  refine lt_of_le_of_ne ?_ ?_
  · obtain ⟨m, hm⟩ := h.exists_count_eq
    intro x
    rw [hm x]
    exact Nat.le_add_right _ _
  · rintro rfl
    have := h.rank_eq
    omega

/-- If `S < T`, then some raise of `S` lies below `T`. -/
theorem exists_isRaise_le {S T : DistinctParts n} (h : S < T) : ∃ U, IsRaise S U ∧ U ≤ T := by
  classical
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.1 h
  -- the largest threshold with different counts
  have hex : ∃ j, S.count j < T.count j := by
    by_contra! hcon
    exact hne (count_injective (funext fun j => le_antisymm (hle j) (hcon j)))
  have hbound : ∀ j, S.count j < T.count j → j < n := by
    intro j hj
    by_contra hjn
    rw [T.count_eq_zero (not_lt.1 hjn)] at hj
    omega
  obtain ⟨j, hj, hmax⟩ : ∃ j, S.count j < T.count j ∧ ∀ k, S.count k < T.count k → k ≤ j := by
    let A := (range n).filter fun j => S.count j < T.count j
    have hA : A.Nonempty := by
      obtain ⟨j, hj⟩ := hex
      exact ⟨j, mem_filter.2 ⟨mem_range.2 (hbound j hj), hj⟩⟩
    refine ⟨A.max' hA, (mem_filter.1 (A.max'_mem hA)).2, fun k hk => ?_⟩
    exact A.le_max' k (mem_filter.2 ⟨mem_range.2 (hbound k hk), hk⟩)
  have hjn := hbound j hj
  have hjS : (⟨j, hjn⟩ : Fin n) ∉ S.parts := by
    intro hjS
    have h1 := S.count_eq_add ⟨j, hjn⟩
    have h2 := T.count_eq_add ⟨j, hjn⟩
    have h3 : ¬ S.count (j + 1) < T.count (j + 1) := fun h => by
      have := hmax _ h
      omega
    have h4 := hle (j + 1)
    rw [ite_eq_left hjS] at h1
    simp only at h1 h2
    split_ifs at h2 <;> omega
  -- the threshold that is raised
  obtain ⟨U, m, hU, hUcount, hmj, hmS⟩ : ∃ (U : DistinctParts n) (m : ℕ), IsRaise S U ∧
      (∀ x, U.count x = S.count x + if x = m then 1 else 0) ∧ m ≤ j ∧
        S.count m = S.count j := by
    let B := S.parts.filter fun i => i.val < j
    have hcount : ∀ m ≤ j, (∀ i ∈ S.parts, i.val < j → i.val < m) → S.count m = S.count j := by
      intro m hm hB
      rw [count, count]
      congr 1
      ext i
      simp only [mem_filter, and_congr_right_iff]
      intro hi
      have := hB i hi
      omega
    rcases B.eq_empty_or_nonempty with hB | hB
    · have hB' : ∀ i ∈ S.parts, ¬ i.val < j := fun i hi hij => by
        have : i ∈ B := mem_filter.2 ⟨hi, hij⟩
        rw [hB] at this
        simp at this
      have h0 : (⟨0, by omega⟩ : Fin n) ∉ S.parts := fun h0 => by
        have h1 := hB' _ h0
        simp only [not_lt, Nat.le_zero] at h1
        subst h1
        exact hjS h0
      have hr : IsRaise S (ofParts (insert ⟨0, by omega⟩ S.parts)) := Or.inl ⟨_, rfl, h0, rfl⟩
      obtain ⟨m, hm⟩ := hr.exists_count_eq
      have hm0 : m = 0 := by
        have h1 := hm 0
        have h2 : ∀ V : DistinctParts n, V.count 0 = V.parts.card := fun V => by simp [count]
        rw [h2, h2, card_insert_of_notMem h0] at h1
        split_ifs at h1 with h3
        · exact h3.symm
        · omega
      exact ⟨_, m, hr, hm, by omega, hcount m (by omega) fun i hi hij => absurd hij (hB' i hi)⟩
    · set i := B.max' hB with hidef
      obtain ⟨hiS, hij⟩ := mem_filter.1 (B.max'_mem hB)
      rw [← hidef] at hiS hij
      have hmaxB : ∀ k ∈ S.parts, k.val < j → k ≤ i := fun k hk hkj =>
        B.le_max' k (mem_filter.2 ⟨hk, hkj⟩)
      let i' : Fin n := ⟨i.val + 1, by omega⟩
      have hi' : i' ∉ S.parts := by
        intro hi'
        rcases Nat.lt_or_ge i'.val j with h1 | h1
        · have h2 : i'.val ≤ i.val := hmaxB i' hi' h1
          simp only [i'] at h2
          omega
        · have h2 : i' = ⟨j, hjn⟩ := Fin.ext (by simp only [i'] at h1 ⊢; omega)
          exact hjS (h2 ▸ hi')
      have hr : IsRaise S (ofParts (insert i' (S.parts.erase i))) :=
        Or.inr ⟨i, i', rfl, hiS, hi', rfl⟩
      obtain ⟨m, hm⟩ := hr.exists_count_eq
      have hmi : m = i.val + 1 := by
        have h1 := hm (i.val + 1)
        by_contra hne'
        rw [ite_eq_right (fun h => hne' h.symm)] at h1
        have h2 : i' ∈ (ofParts (insert i' (S.parts.erase i))).parts := mem_insert_self _ _
        have h3 := count_eq_add (ofParts (insert i' (S.parts.erase i))) i'
        have h4 := S.count_eq_add i'
        rw [ite_eq_left h2] at h3
        rw [ite_eq_right hi'] at h4
        have h5 := hm (i'.val + 1)
        have h6 : (i' : ℕ) = i.val + 1 := rfl
        rw [h6] at h3 h4 h5
        split_ifs at h5 <;> omega
      refine ⟨_, m, hr, hm, by omega, hcount m (by omega) fun k hk hkj => ?_⟩
      have : k.val ≤ i.val := hmaxB k hk hkj
      omega
  refine ⟨U, hU, fun x => ?_⟩
  rw [hUcount]
  split_ifs with hx
  · subst hx
    change S.count x + 1 ≤ T.count x
    have h1 : T.count j ≤ T.count x :=
      card_le_card fun i hi => mem_filter.2 ⟨(mem_filter.1 hi).1, hmj.trans (mem_filter.1 hi).2⟩
    omega
  · exact hle x

/-- A function on `M(n)` that increases under raises is strictly increasing. -/
theorem strictMono_of_isRaise {R : Type*} [Preorder R] {g : DistinctParts n → R}
    (hg : ∀ S T, IsRaise S T → g S < g T) : StrictMono g := by
  intro S
  induction S using WellFoundedGT.induction with
  | ind S ih =>
    intro T h
    obtain ⟨U, hU, hUT⟩ := exists_isRaise_le h
    rcases hUT.eq_or_lt with rfl | hlt
    · exact hg S U hU
    · exact (hg S U hU).trans (ih U hU.lt hlt)

theorem rank_strictMono : StrictMono (rank : DistinctParts n → ℕ) :=
  strictMono_of_isRaise fun S T h => by
    have := h.rank_eq
    omega

/-- The elements that cover `S` are the raises of `S`. -/
theorem covBy_iff_isRaise {S T : DistinctParts n} : S ⋖ T ↔ IsRaise S T := by
  constructor
  · intro h
    obtain ⟨U, hU, hUT⟩ := exists_isRaise_le h.lt
    rcases hUT.eq_or_lt with rfl | hlt
    · exact hU
    · exact absurd hlt (h.2 hU.lt)
  · intro h
    refine ⟨h.lt, fun U h1 h2 => ?_⟩
    have h3 := rank_strictMono h1
    have h4 := rank_strictMono h2
    have := h.rank_eq
    omega

/-- The poset `M(n)` is graded by the sum of the elements. -/
instance : GradeOrder ℕ (DistinctParts n) where
  grade := rank
  grade_strictMono := rank_strictMono
  covBy_grade _ _ h := by
    rw [Nat.covBy_iff_add_one_eq]
    exact (covBy_iff_isRaise.1 h).rank_eq.symm

theorem rank_eq_of_covBy {S T : DistinctParts n} (h : S ⋖ T) : T.rank = S.rank + 1 :=
  (covBy_iff_isRaise.1 h).rank_eq

/-- The least element of `M(n)` is the empty set, the greatest is `{1, …, n}`. -/
instance : BoundedOrder (DistinctParts n) where
  bot := ofParts ∅
  bot_le S j := by simp [count]
  top := ofParts univ
  le_top S j := card_le_card (filter_subset_filter _ (subset_univ _))

@[simp]
theorem rank_bot : (⊥ : DistinctParts n).rank = 0 := rfl

/-- The rank of `M(n)` is `binom (n + 1) 2`. -/
@[simp]
theorem rank_top : (⊤ : DistinctParts n).rank = (n + 1).choose 2 := by
  change ∑ i : Fin n, (i.val + 1) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1)]
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right,
      add_comm]

theorem rank_le (S : DistinctParts n) : S.rank ≤ (n + 1).choose 2 := by
  rw [← rank_top]
  exact rank_strictMono.monotone le_top

/-! ### The representation of `sl₂` -/

section Operators

variable (K : Type*) [Field K]

/-- The operator that inserts the element `j`: the basis vector of `S` goes to the one of
`S ∪ {j}`, or to zero if `j` is an element of `S`. -/
def insertOp (j : Fin n) : Module.End K (DistinctParts n → K) where
  toFun φ S := if j ∈ S.parts then φ (ofParts (S.parts.erase j)) else 0
  map_add' φ ψ := by ext S; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c φ := by ext S; simp only [Pi.smul_apply]; split_ifs <;> simp

/-- The operator that removes the element `j`: the basis vector of `S` goes to the one of
`S \ {j}`, or to zero if `j` is not an element of `S`. -/
def removeOp (j : Fin n) : Module.End K (DistinctParts n → K) where
  toFun φ S := if j ∈ S.parts then 0 else φ (ofParts (insert j S.parts))
  map_add' φ ψ := by ext S; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c φ := by ext S; simp only [Pi.smul_apply]; split_ifs <;> simp

variable {K}

theorem insertOp_apply (j : Fin n) (φ : DistinctParts n → K) (S : DistinctParts n) :
    insertOp K j φ S = if j ∈ S.parts then φ (ofParts (S.parts.erase j)) else 0 := rfl

theorem removeOp_apply (j : Fin n) (φ : DistinctParts n → K) (S : DistinctParts n) :
    removeOp K j φ S = if j ∈ S.parts then 0 else φ (ofParts (insert j S.parts)) := rfl

theorem commute_insertOp (i j : Fin n) : Commute (insertOp K i) (insertOp K j) := by
  rcases eq_or_ne i j with rfl | h
  · exact Commute.refl _
  refine LinearMap.ext fun φ => funext fun S => ?_
  change (insertOp K i) ((insertOp K j) φ) S = (insertOp K j) ((insertOp K i) φ) S
  simp only [insertOp_apply, mem_erase, erase_right_comm]
  split_ifs <;> simp_all

theorem commute_removeOp (i j : Fin n) : Commute (removeOp K i) (removeOp K j) := by
  rcases eq_or_ne i j with rfl | h
  · exact Commute.refl _
  refine LinearMap.ext fun φ => funext fun S => ?_
  change (removeOp K i) ((removeOp K j) φ) S = (removeOp K j) ((removeOp K i) φ) S
  simp only [removeOp_apply, mem_insert, h, h.symm, Finset.insert_comm i j]
  split_ifs <;> simp_all

theorem commute_insertOp_removeOp {i j : Fin n} (h : i ≠ j) :
    Commute (insertOp K i) (removeOp K j) := by
  refine LinearMap.ext fun φ => funext fun S => ?_
  change (insertOp K i) ((removeOp K j) φ) S = (removeOp K j) ((insertOp K i) φ) S
  simp only [removeOp_apply, insertOp_apply, mem_insert, mem_erase, h,
    erase_insert_of_ne h.symm]
  split_ifs <;> simp_all

theorem insertOp_mul_removeOp_apply (j : Fin n) (φ : DistinctParts n → K) (S : DistinctParts n) :
    (insertOp K j * removeOp K j) φ S = if j ∈ S.parts then φ S else 0 := by
  simp only [mul_apply_eq_comp, insertOp_apply, removeOp_apply, notMem_erase, ite_false]
  split_ifs with h
  · rw [insert_erase h]
  · rfl

theorem removeOp_mul_insertOp_apply (j : Fin n) (φ : DistinctParts n → K) (S : DistinctParts n) :
    (removeOp K j * insertOp K j) φ S = if j ∈ S.parts then 0 else φ S := by
  simp only [mul_apply_eq_comp, insertOp_apply, removeOp_apply, mem_insert_self, ite_true]
  split_ifs with h
  · rfl
  · rw [erase_insert h]

variable (K) in
/-- The operator that inserts the element before `j`; the identity if `j` is the first element. -/
def insertPrevOp (j : Fin n) : Module.End K (DistinctParts n → K) :=
  if h : j.val = 0 then 1 else insertOp K ⟨j.val - 1, by omega⟩

variable (K) in
/-- The operator that removes the element before `j`; the identity if `j` is the first element. -/
def removePrevOp (j : Fin n) : Module.End K (DistinctParts n → K) :=
  if h : j.val = 0 then 1 else removeOp K ⟨j.val - 1, by omega⟩

variable (K) in
/-- The operator that replaces the element before `j` by `j`; for the first element `j` it inserts
`j`. -/
def raiseOp (j : Fin n) : Module.End K (DistinctParts n → K) := insertOp K j * removePrevOp K j

variable (K) in
/-- The operator that replaces `j` by the element before `j`; for the first element `j` it removes
`j`. -/
def lowerOp (j : Fin n) : Module.End K (DistinctParts n → K) := insertPrevOp K j * removeOp K j

theorem commute_insertPrevOp_insertOp (i j : Fin n) :
    Commute (insertPrevOp K i) (insertOp K j) := by
  unfold insertPrevOp
  split_ifs with h
  · exact Commute.one_left _
  · exact commute_insertOp _ _

theorem commute_removePrevOp_removeOp (i j : Fin n) :
    Commute (removePrevOp K i) (removeOp K j) := by
  unfold removePrevOp
  split_ifs with h
  · exact Commute.one_left _
  · exact commute_removeOp _ _

theorem commute_insertPrevOp_removeOp (j : Fin n) :
    Commute (insertPrevOp K j) (removeOp K j) := by
  unfold insertPrevOp
  split_ifs with h
  · exact Commute.one_left _
  · refine commute_insertOp_removeOp fun h' => ?_
    have := congrArg Fin.val h'
    simp only at this
    omega

theorem commute_insertOp_removePrevOp (j : Fin n) :
    Commute (insertOp K j) (removePrevOp K j) := by
  unfold removePrevOp
  split_ifs with h
  · exact Commute.one_right _
  · refine commute_insertOp_removeOp fun h' => ?_
    have := congrArg Fin.val h'
    simp only at this
    omega

theorem commute_insertPrevOp_removePrevOp {i j : Fin n} (hij : i ≠ j) :
    Commute (insertPrevOp K i) (removePrevOp K j) := by
  unfold insertPrevOp removePrevOp
  split_ifs with h h'
  · exact Commute.one_left _
  · exact Commute.one_left _
  · exact Commute.one_right _
  · refine commute_insertOp_removeOp fun h' => hij (Fin.ext ?_)
    have := congrArg Fin.val h'
    simp only at this
    omega

/-- The raising and lowering operators of different elements commute. -/
theorem commute_raiseOp_lowerOp {i j : Fin n} (h : i ≠ j) :
    Commute (raiseOp K i) (lowerOp K j) :=
  ((commute_insertPrevOp_insertOp j i).symm.mul_right (commute_insertOp_removeOp h)).mul_left
    ((commute_insertPrevOp_removePrevOp h.symm).symm.mul_right (commute_removePrevOp_removeOp i j))

/-- The eigenvalues of the commutator of the raising and the lowering operator of `j`. -/
def raiseWeight (K : Type*) [Field K] (χ : ℕ → K) (j : ℕ) : K :=
  if j = 0 then 2 * χ 0 - 1 else χ j - χ (j - 1)

/-- The indicator function of a set of parts, as a function on the natural numbers. -/
def indicator (K : Type*) [Field K] (S : DistinctParts n) (m : ℕ) : K :=
  if m ∈ S.parts.map Fin.valEmbedding then 1 else 0

theorem indicator_val (S : DistinctParts n) (j : Fin n) :
    indicator K S j = if j ∈ S.parts then 1 else 0 := by
  unfold indicator
  congr 1
  exact propext (mem_map' Fin.valEmbedding)

theorem commutator_raiseOp_lowerOp (j : Fin n) (φ : DistinctParts n → K) (S : DistinctParts n) :
    (raiseOp K j * lowerOp K j - lowerOp K j * raiseOp K j) φ S =
      raiseWeight K (indicator K S) j * φ S := by
  have h1 : raiseOp K j * lowerOp K j =
      (insertOp K j * removeOp K j) * (removePrevOp K j * insertPrevOp K j) := by
    unfold raiseOp lowerOp
    rw [(commute_insertPrevOp_removeOp j).eq, mul_assoc, ← mul_assoc (removePrevOp K j),
      (commute_removePrevOp_removeOp j j).eq]
    simp only [mul_assoc]
  have h2 : lowerOp K j * raiseOp K j =
      (removeOp K j * insertOp K j) * (insertPrevOp K j * removePrevOp K j) := by
    unfold raiseOp lowerOp
    rw [(commute_insertPrevOp_removeOp j).eq, mul_assoc, ← mul_assoc (insertPrevOp K j),
      (commute_insertPrevOp_insertOp j j).eq]
    simp only [mul_assoc]
  rw [h1, h2, LinearMap.sub_apply, Pi.sub_apply, mul_apply_eq_comp (insertOp K j * removeOp K j),
    mul_apply_eq_comp (removeOp K j * insertOp K j), insertOp_mul_removeOp_apply,
    removeOp_mul_insertOp_apply]
  unfold raiseWeight
  by_cases h0 : j.val = 0
  · have h3 : insertPrevOp K j = 1 := dite_eq_left_of_eq_true (eq_true h0)
    have h4 : removePrevOp K j = 1 := dite_eq_left_of_eq_true (eq_true h0)
    rw [h3, h4, ite_eq_left h0, ← h0, indicator_val]
    simp only [mul_one, one_apply_eq_self]
    split_ifs <;> ring
  · have h3 : insertPrevOp K j = insertOp K ⟨j.val - 1, by omega⟩ :=
      dite_eq_right_of_eq_false (eq_false h0)
    have h4 : removePrevOp K j = removeOp K ⟨j.val - 1, by omega⟩ :=
      dite_eq_right_of_eq_false (eq_false h0)
    have h5 : indicator K S (j.val - 1) =
        if (⟨j.val - 1, by omega⟩ : Fin n) ∈ S.parts then 1 else 0 :=
      indicator_val S ⟨j.val - 1, by omega⟩
    rw [h3, h4, ite_eq_right h0, insertOp_mul_removeOp_apply, removeOp_mul_insertOp_apply,
      indicator_val, h5]
    split_ifs <;> ring

variable (K) in
/-- The coefficients of the lowering operators. -/
def lowerCoeff (n j : ℕ) : K :=
  if j = 0 then ((n + 1).choose 2 : ℕ) else 2 * ((n + 1).choose 2 : ℕ) - j * (j + 1)

/-- The weights of the commutators add up to twice the rank minus the rank of `M(n)`. -/
theorem sum_lowerCoeff_mul (n : ℕ) (χ : ℕ → K) (m : ℕ) :
    ∑ j ∈ range (m + 1), lowerCoeff K n j * raiseWeight K χ j =
      2 * ∑ j ∈ range (m + 1), ((j : K) + 1) * χ j - ((n + 1).choose 2 : ℕ) +
        (2 * ((n + 1).choose 2 : ℕ) - (m + 1) * (m + 2)) * χ m := by
  induction m with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, lowerCoeff, raiseWeight, ite_true]
    push_cast
    ring
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ _ (m + 1), lowerCoeff, raiseWeight,
      ite_eq_right m.succ_ne_zero, ite_eq_right m.succ_ne_zero, Nat.add_sub_cancel]
    push_cast
    ring

variable (K) in
/-- The raising operator of `M(n)`. -/
def raising (n : ℕ) : Module.End K (DistinctParts n → K) := ∑ j : Fin n, raiseOp K j

variable (K) in
/-- The lowering operator of `M(n)`. -/
def lowering (n : ℕ) : Module.End K (DistinctParts n → K) :=
  ∑ j : Fin n, lowerCoeff K n j • lowerOp K j

theorem two_mul_choose (n : ℕ) : (2 : K) * ((n + 1).choose 2 : ℕ) = n * (n + 1) := by
  have h : 2 * (n + 1).choose 2 = n * (n + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm 2,
      Nat.div_mul_cancel (by simpa [mul_comm] using Nat.even_mul_succ_self n |>.two_dvd), mul_comm]
  exact_mod_cast congrArg (Nat.cast (R := K)) h

theorem commutator_raising_lowering (φ : DistinctParts n → K) (S : DistinctParts n) :
    (raising K n * lowering K n - lowering K n * raising K n) φ S =
      (2 * (S.rank : K) - ((n + 1).choose 2 : ℕ)) * φ S := by
  have h1 : raising K n * lowering K n - lowering K n * raising K n =
      ∑ j : Fin n, lowerCoeff K n j • (raiseOp K j * lowerOp K j - lowerOp K j * raiseOp K j) := by
    unfold raising lowering
    rw [sum_mul_sum, sum_mul_sum, sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_sub_distrib, sum_eq_single j]
    · rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    · intro i _ hij
      rw [mul_smul_comm, smul_mul_assoc, (commute_raiseOp_lowerOp hij).eq, sub_self]
    · simp
  rw [h1, LinearMap.sum_apply, Finset.sum_apply]
  simp only [LinearMap.smul_apply, Pi.smul_apply, commutator_raiseOp_lowerOp, smul_eq_mul,
    ← mul_assoc]
  rw [← sum_mul]
  congr 1
  have h2 : (S.rank : K) = ∑ j ∈ range n, ((j : K) + 1) * indicator K S j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ((j : K) + 1) * indicator K S j)]
    simp only [indicator_val, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, rank]
    push_cast
    rfl
  rw [Fin.sum_univ_eq_sum_range (fun j => lowerCoeff K n j * raiseWeight K (indicator K S) j), h2]
  cases n with
  | zero => simp
  | succ m =>
    rw [sum_lowerCoeff_mul, two_mul_choose]
    push_cast
    ring

/-- A nonzero coefficient of the raising operator belongs to a raise. -/
theorem isRaise_of_raising_ne_zero {S T : DistinctParts n}
    (h : raising K n (Pi.single S 1) T ≠ 0) : IsRaise S T := by
  unfold raising at h
  rw [LinearMap.sum_apply, Finset.sum_apply] at h
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h
  unfold raiseOp removePrevOp at hj
  rw [mul_apply_eq_comp, insertOp_apply] at hj
  split_ifs at hj with h1 h2
  · have h3 : ofParts (T.parts.erase j) = S := by
      by_contra hne
      exact hj (Pi.single_eq_of_ne hne _)
    refine Or.inl ⟨j, h2, ?_, ?_⟩
    · rw [← h3]
      exact notMem_erase _ _
    · rw [← h3]
      exact (insert_erase h1).symm
  · rw [removeOp_apply] at hj
    split_ifs at hj with h3
    · exact absurd rfl hj
    · have h4 : ofParts (insert (⟨j.val - 1, by omega⟩ : Fin n) (T.parts.erase j)) = S := by
        by_contra hne
        exact hj (Pi.single_eq_of_ne hne _)
      have h5 : j ≠ ⟨j.val - 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h
        simp only at this
        omega
      refine Or.inr ⟨⟨j.val - 1, by omega⟩, j, by simp only; omega, ?_, ?_, ?_⟩
      · rw [← h4]
        exact mem_insert_self _ _
      · rw [← h4]
        simp [h5]
      · rw [← h4, erase_insert h3, insert_erase h1]
  · exact absurd rfl hj

/-- A nonzero coefficient of the lowering operator belongs to a raise in the opposite direction. -/
theorem isRaise_of_lowering_ne_zero {S T : DistinctParts n}
    (h : lowering K n (Pi.single S 1) T ≠ 0) : IsRaise T S := by
  unfold lowering at h
  rw [LinearMap.sum_apply, Finset.sum_apply] at h
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at hj
  replace hj := right_ne_zero_of_mul hj
  unfold lowerOp insertPrevOp at hj
  rw [mul_apply_eq_comp] at hj
  split_ifs at hj with h2
  · rw [one_apply_eq_self, removeOp_apply] at hj
    split_ifs at hj with h1
    · exact absurd rfl hj
    · have h3 : ofParts (insert j T.parts) = S := by
        by_contra hne
        exact hj (Pi.single_eq_of_ne hne _)
      exact Or.inl ⟨j, h2, h1, by rw [← h3]⟩
  · rw [insertOp_apply] at hj
    split_ifs at hj with h1
    · rw [removeOp_apply] at hj
      split_ifs at hj with h3
      · exact absurd rfl hj
      · have h4 : ofParts (insert j (T.parts.erase ⟨j.val - 1, by omega⟩)) = S := by
          by_contra hne
          exact hj (Pi.single_eq_of_ne hne _)
        have h5 : j ≠ ⟨j.val - 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h
          simp only at this
          omega
        exact Or.inr ⟨⟨j.val - 1, by omega⟩, j, by simp only; omega, h1,
          fun h => h3 (mem_erase.2 ⟨h5, h⟩), by rw [← h4]⟩
    · exact absurd rfl hj

end Operators

variable (K : Type*) [Field K]

/-- The matrix of the raising operator of `M(n)`. -/
noncomputable def raisingMatrix (n : ℕ) : Matrix (DistinctParts n) (DistinctParts n) K :=
  LinearMap.toMatrix' (raising K n)

/-- The matrix of the lowering operator of `M(n)`. -/
noncomputable def loweringMatrix (n : ℕ) : Matrix (DistinctParts n) (DistinctParts n) K :=
  LinearMap.toMatrix' (lowering K n)

/-- **Proctor's representation.** The raising and the lowering matrix define a representation of
`sl₂` on the poset `M(n)`. -/
theorem isSlTwoPair (n : ℕ) :
    IsSlTwoPair (rank : DistinctParts n → ℕ) ((n + 1).choose 2) (raisingMatrix K n)
      (loweringMatrix K n) where
  rank_le := rank_le
  isRankRaising S T h := by
    rw [raisingMatrix, LinearMap.toMatrix'_apply] at h
    have h1 := isRaise_of_raising_ne_zero h
    exact ⟨h1.lt, h1.rank_eq⟩
  rank_lowering S T h := by
    rw [loweringMatrix, LinearMap.toMatrix'_apply] at h
    exact (isRaise_of_lowering_ne_zero h).rank_eq
  commutator := by
    rw [raisingMatrix, loweringMatrix, ← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_mul,
      ← map_sub]
    ext T S
    rw [LinearMap.toMatrix'_apply, commutator_raising_lowering, Matrix.diagonal_apply,
      Pi.single_apply]
    split_ifs <;> simp

/-- **Stanley's theorem on `M(n)`.** The poset `M(n)` is rank-symmetric, rank-unimodal and strongly
Sperner. -/
theorem isPeck (n : ℕ) : IsPeck (rank : DistinctParts n → ℕ) ((n + 1).choose 2) :=
  (isSlTwoPair ℚ n).isPeck

end DistinctParts

end TopComb.PeckPosets
