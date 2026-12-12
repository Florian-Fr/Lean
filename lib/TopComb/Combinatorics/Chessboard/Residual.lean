module

public import TopComb.Combinatorics.Chessboard.Order
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The residual board above the first unused label

After fixing the first column and the occupied labels below the first hole, the remaining
placement is a full placement on a smaller multiple chessboard. The original shellability
inequality passes to this board. This is the recursive reduction for the shelling of
Jojić--Vrećica--Živaljević, arXiv:1412.0386, Theorem 4.4, cited in Frick,
arXiv:1702.05466, Theorem 3.1.
-/

@[expose] public section

open Finset

namespace TopComb.Chessboard

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- The remaining capacity of each tail column above a cut. -/
def residualCapacity (k : Fin (n + 1) → ℕ) (h : WithTop α)
    (A : Fin (n + 1) → Finset α) : Fin n → ℕ :=
  fun i => k i.succ - (prefixRows h A i).card

/-- A cut through an unused label partitions every remaining column. -/
theorem prefixRows_union_residualRows {h : WithTop α} {A : Fin (n + 1) → Finset α}
    (hfresh : ∀ i a, a ∈ A i → (a : WithTop α) ≠ h) (i : Fin n) :
    prefixRows h A i ∪ residualRows h A i = A i.succ := by
  ext a
  simp only [mem_union, mem_prefixRows, mem_residualRows]
  constructor
  · rintro (ha | ha)
    · exact ha.1
    · exact ha.1
  · intro ha
    rcases lt_or_gt_of_ne (hfresh i.succ a ha) with hlt | hgt
    · exact Or.inl ⟨ha, hlt⟩
    · exact Or.inr ⟨ha, hgt⟩

theorem disjoint_prefixRows_residualRows (h : WithTop α)
    (A : Fin (n + 1) → Finset α) (i : Fin n) :
    Disjoint (prefixRows h A i) (residualRows h A i) := by
  apply disjoint_left.mpr
  intro a ha hb
  exact lt_asymm (mem_prefixRows.mp ha).2 (mem_residualRows.mp hb).2

/-- The capacities below and above an unused cut sum to the original column size. -/
theorem card_prefixRows_add_card_residualRows {h : WithTop α}
    {A : Fin (n + 1) → Finset α}
    (hfresh : ∀ i a, a ∈ A i → (a : WithTop α) ≠ h) (i : Fin n) :
    (prefixRows h A i).card + (residualRows h A i).card = (A i.succ).card := by
  rw [← card_union_of_disjoint (disjoint_prefixRows_residualRows h A i),
    prefixRows_union_residualRows hfresh]

/-- Restriction above an unused cut is a full placement on the residual board. -/
theorem IsPlacement.residualRows {U : Finset α} {k : Fin (n + 1) → ℕ}
    {A : Fin (n + 1) → Finset α} (hA : IsPlacement U k A) {h : WithTop α}
    (hfresh : ∀ i a, a ∈ A i → (a : WithTop α) ≠ h) :
    IsPlacement (residualGround U (A 0) h) (residualCapacity k h A) (residualRows h A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i a ha
    obtain ⟨hai, hlt⟩ := mem_residualRows.mp ha
    refine mem_residualGround.mpr ⟨hA.1 i.succ hai, ?_, hlt⟩
    intro ha0
    exact disjoint_left.mp (hA.2.2 (Fin.succ_ne_zero i)) hai ha0
  · intro i
    have hcard := card_prefixRows_add_card_residualRows hfresh i
    rw [hA.2.1] at hcard
    dsimp [residualCapacity]
    omega
  · intro i j hij
    exact (hA.2.2 (fun h => hij (Fin.succ_inj.mp h))).mono
      (filter_subset _ _) (filter_subset _ _)

/-- The residual placement above the first unused ground label. -/
def Placement.residual {U : Finset α} {k : Fin (n + 1) → ℕ} (A : Placement U k) :
    Placement (residualGround U (A 0) (firstHole U A))
      (residualCapacity k (firstHole U A) A) :=
  ⟨residualRows (firstHole U A) A,
    A.property.residualRows (fun _ _ ha => coe_ne_firstHole_of_mem_row ha)⟩

@[simp]
theorem Placement.residual_apply {U : Finset α} {k : Fin (n + 1) → ℕ}
    (A : Placement U k) (i : Fin n) :
    A.residual i = residualRows (firstHole U A) A i := rfl

/-- The labels below the first hole outside the first column are exactly the tail prefixes. -/
theorem Placement.prefix_support_eq {U : Finset α} {k : Fin (n + 1) → ℕ}
    (A : Placement U k) :
    support (prefixRows (firstHole U A) A) =
      (U \ A 0).filter (fun a : α => (a : WithTop α) < firstHole U A) := by
  ext a
  constructor
  · intro ha
    obtain ⟨i, hi⟩ := mem_support.mp ha
    obtain ⟨hai, hlt⟩ := mem_prefixRows.mp hi
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨A.subset_ground i.succ hai, ?_⟩, hlt⟩
    intro ha0
    exact disjoint_left.mp (A.disjoint (Fin.succ_ne_zero i)) hai ha0
  · intro ha
    obtain ⟨has, hlt⟩ := mem_filter.mp ha
    obtain ⟨haU, ha0⟩ := mem_sdiff.mp has
    obtain ⟨i, hai⟩ := exists_mem_row_of_lt_firstHole haU hlt
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact (ha0 hai).elim
    · exact mem_support.mpr ⟨j, mem_prefixRows.mpr ⟨hai, hlt⟩⟩

theorem Placement.card_prefix_support {U : Finset α} {k : Fin (n + 1) → ℕ}
    (A : Placement U k) (h : WithTop α) :
    (support (prefixRows h A)).card = ∑ i, (prefixRows h A i).card := by
  rw [support, card_biUnion]
  intro i _ j _ hij
  exact (A.disjoint (fun h => hij (Fin.succ_inj.mp h))).mono
    (filter_subset _ _) (filter_subset _ _)

private theorem card_partition_at_mem (S : Finset α) {h : α} (hh : h ∈ S) :
    S.card = (S.filter (· < h)).card + 1 + (S.filter (h < ·)).card := by
  have hdis : Disjoint (S.filter (· < h)) (S.filter (h < ·)) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact lt_asymm (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hnot : h ∉ S.filter (· < h) ∪ S.filter (h < ·) := by simp
  have hS : S = insert h (S.filter (· < h) ∪ S.filter (h < ·)) := by
    ext a
    constructor
    · intro ha
      rcases lt_trichotomy a h with hlt | rfl | hgt
      · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨ha, hlt⟩))
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨ha, hgt⟩))
    · intro ha
      rcases mem_insert.mp ha with rfl | ha
      · exact hh
      · rcases mem_union.mp ha with ha | ha
        · exact (mem_filter.mp ha).1
        · exact (mem_filter.mp ha).1
  calc
    S.card = (insert h (S.filter (· < h) ∪ S.filter (h < ·))).card := congrArg card hS
    _ = (S.filter (· < h)).card + (S.filter (h < ·)).card + 1 := by
      rw [card_insert_of_notMem hnot, card_union_of_disjoint hdis]
    _ = _ := by omega

/-- Ground labels split into the first column, the prefixes, the first hole, and residual board. -/
theorem Placement.card_ground_eq {U : Finset α} {k : Fin (n + 1) → ℕ}
    (A : Placement U k) (hcap : ∑ i, k i < U.card) :
    U.card = k 0 + (∑ i, (prefixRows (firstHole U A) A i).card) + 1 +
      (residualGround U (A 0) (firstHole U A)).card := by
  obtain ⟨h, hh⟩ := A.exists_firstHole hcap
  obtain ⟨hhU, hhA⟩ := mem_holes.mp (firstHole_mem hh)
  have hpart := card_partition_at_mem (U \ A 0) (mem_sdiff.mpr ⟨hhU, hhA 0⟩)
  have hpref := A.prefix_support_eq
  rw [hh] at hpref
  have hleft : ((U \ A 0).filter (· < h)).card =
      ∑ i, (prefixRows (firstHole U A) A i).card := by
    rw [hh, ← A.card_prefix_support]
    congr 1
    simpa using hpref.symm
  have hright : ((U \ A 0).filter (h < ·)).card =
      (residualGround U (A 0) (firstHole U A)).card := by
    simp [residualGround, hh]
  rw [hleft, hright, card_sdiff_of_subset (A.subset_ground 0), A.card] at hpart
  have hle : k 0 ≤ U.card := by
    simpa using card_le_card (A.subset_ground 0)
  omega

/-- Total capacity decomposes into the first column, the prefixes, and residual capacities. -/
theorem Placement.sum_capacity_eq {U : Finset α} {k : Fin (n + 1) → ℕ}
    (A : Placement U k) :
    (∑ i, k i) = k 0 + (∑ i, (prefixRows (firstHole U A) A i).card) +
      ∑ i, residualCapacity k (firstHole U A) A i := by
  have hrow (i : Fin n) :
      k i.succ = (prefixRows (firstHole U A) A i).card +
        residualCapacity k (firstHole U A) A i := by
    have hcard := card_prefixRows_add_card_residualRows (A := A) (h := firstHole U A)
      (fun _ _ ha => coe_ne_firstHole_of_mem_row (U := U) ha) i
    rw [A.card] at hcard
    have hr := A.residual.card i
    change (residualRows (firstHole U A) A i).card = _ at hr
    omega
  rw [Fin.sum_univ_succ]
  simp_rw [hrow]
  rw [sum_add_distrib]
  omega

/-- The shellability size inequality passes to the residual board. -/
theorem Placement.residual_slack {U : Finset α} {k : Fin (n + 1) → ℕ}
    (A : Placement U k) (hn : 0 < n)
    (hslack : (∑ i, k i) + (n + 1) ≤ U.card + 1) :
    (∑ i, residualCapacity k (firstHole U A) A i) + n ≤
      (residualGround U (A 0) (firstHole U A)).card + 1 := by
  have hcap : ∑ i, k i < U.card := by omega
  have hground := A.card_ground_eq hcap
  have hsum := A.sum_capacity_eq
  omega

theorem residualCapacity_eq_of_prefixRows_eq {k : Fin (n + 1) → ℕ}
    {h g : WithTop α} {A B : Fin (n + 1) → Finset α}
    (hprefix : prefixRows h A = prefixRows g B) :
    residualCapacity k h A = residualCapacity k g B := by
  funext i
  simp only [residualCapacity, congrFun hprefix i]

theorem residualCapacity_eq_of_shellingHead_eq {U V : Finset α} {k : Fin (n + 1) → ℕ}
    {A B : Fin (n + 1) → Finset α} (hhead : shellingHead U A = shellingHead V B) :
    residualCapacity k (firstHole U A) A = residualCapacity k (firstHole V B) B :=
  residualCapacity_eq_of_prefixRows_eq (shellingHead_eq_iff.mp hhead).2.2

theorem residualGround_eq_of_shellingHead_eq {U : Finset α}
    {A B : Fin (n + 1) → Finset α} (hhead : shellingHead U A = shellingHead U B) :
    residualGround U (A 0) (firstHole U A) = residualGround U (B 0) (firstHole U B) := by
  obtain ⟨h0, hh, _⟩ := shellingHead_eq_iff.mp hhead
  rw [h0, hh]

/-- Moving a tail rook above a fixed cut agrees with the move on the residual board. -/
theorem residualRows_move {h : WithTop α} (A : Fin (n + 1) → Finset α)
    (s : Fin n) (a c : α) (hc : h < (c : WithTop α)) :
    residualRows h (moveRows A s.succ a c) = moveRows (residualRows h A) s a c := by
  funext i
  by_cases hi : i = s
  · subst i
    simp only [residualRows, moveRows_apply_self]
    rw [filter_insert, ite_eq_left hc, filter_erase]
  · have his : i.succ ≠ s.succ := fun h => hi (Fin.succ_inj.mp h)
    simp [residualRows, moveRows, hi, his]

end TopComb.Chessboard
