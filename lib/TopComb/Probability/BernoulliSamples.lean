module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Random subsets of a finite set as finite sums

A random sample `S` of a finite set `V`, drawn by independent trials with probability `p` for each
element, takes the value `S ⊆ V` with probability `p ^ |S| (1 - p) ^ (|V| - |S|)`. Expectations are
finite sums over all subsets, and no measure theory is needed.

* `TopComb.FiniteSample.bernoulliMean p V f`: the expectation of `f S`;
  `TopComb.FiniteSample.bernoulliProb p V P`: the probability of the event `P S`.
* Linearity, monotonicity, and `exists_le_bernoulliMean`: some sample has a value that is at most
  the expectation.
* `bernoulliMean_insert`: the last trial; `bernoulliMean_union`: independence of the trials in two
  disjoint sets.
* `bernoulliProb_subset_and_disjoint`: for disjoint sets `A, B ⊆ V`, the event `A ⊆ S`,
  `B ∩ S = ∅` has probability `p ^ |A| (1 - p) ^ |B|`.
* `bernoulliMean_half`: for `p = 1/2` it is the average over all subsets.
* `card_filter_powersetCard_subset_and_disjoint`: the corresponding count for the samples that are
  distributed uniformly over the subsets of size `r`. Expectations for these are
  `𝔼 S ∈ V.powersetCard r, f S` with `Finset.expect` of Mathlib.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.5.
-/

noncomputable section

open Finset

namespace TopComb.FiniteSample

variable {α ι : Type*} {p : ℝ} {V : Finset α} {f g : Finset α → ℝ}

/-- **The expectation of `f S`** for a random subset `S` of `V` that contains each element of `V`
independently with probability `p`. -/
def bernoulliMean (p : ℝ) (V : Finset α) (f : Finset α → ℝ) : ℝ :=
  ∑ S ∈ V.powerset, p ^ #S * (1 - p) ^ (#V - #S) * f S

open scoped Classical in
/-- **The probability of the event `P S`** for a random subset `S` of `V` that contains each element
of `V` independently with probability `p`. -/
def bernoulliProb (p : ℝ) (V : Finset α) (P : Finset α → Prop) : ℝ :=
  bernoulliMean p V fun S => if P S then 1 else 0

/-! ### Expectations -/

theorem bernoulliMean_congr (h : ∀ S ⊆ V, f S = g S) : bernoulliMean p V f = bernoulliMean p V g :=
  sum_congr rfl fun S hS => by rw [h S (mem_powerset.1 hS)]

theorem bernoulliMean_mono (hp : 0 ≤ p) (hp1 : p ≤ 1) (h : ∀ S ⊆ V, f S ≤ g S) :
    bernoulliMean p V f ≤ bernoulliMean p V g := by
  have hp1' := sub_nonneg.2 hp1
  exact sum_le_sum fun S hS =>
    mul_le_mul_of_nonneg_left (h S (mem_powerset.1 hS)) (by positivity)

theorem bernoulliMean_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (h : ∀ S ⊆ V, 0 ≤ f S) :
    0 ≤ bernoulliMean p V f := by
  have hp1' := sub_nonneg.2 hp1
  exact sum_nonneg fun S hS => mul_nonneg (by positivity) (h S (mem_powerset.1 hS))

/-- The probabilities of all samples have the sum `1`. -/
@[simp] theorem bernoulliMean_const (p : ℝ) (V : Finset α) (c : ℝ) :
    bernoulliMean p V (fun _ => c) = c := by
  rw [bernoulliMean, ← sum_mul, sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow, one_mul]

theorem bernoulliMean_add (p : ℝ) (V : Finset α) (f g : Finset α → ℝ) :
    bernoulliMean p V (fun S => f S + g S) = bernoulliMean p V f + bernoulliMean p V g := by
  simp only [bernoulliMean, mul_add, sum_add_distrib]

theorem bernoulliMean_const_mul (p : ℝ) (V : Finset α) (c : ℝ) (f : Finset α → ℝ) :
    bernoulliMean p V (fun S => c * f S) = c * bernoulliMean p V f := by
  simp only [bernoulliMean, mul_sum]
  exact sum_congr rfl fun S _ => by ring

theorem bernoulliMean_sum (p : ℝ) (V : Finset α) (I : Finset ι) (F : ι → Finset α → ℝ) :
    bernoulliMean p V (fun S => ∑ i ∈ I, F i S) = ∑ i ∈ I, bernoulliMean p V (F i) := by
  simp only [bernoulliMean, mul_sum]
  exact sum_comm

/-- **Some sample has a value that is at most the expectation.** -/
theorem exists_le_bernoulliMean (hp : 0 ≤ p) (hp1 : p ≤ 1) (V : Finset α) (f : Finset α → ℝ) :
    ∃ S ⊆ V, f S ≤ bernoulliMean p V f := by
  obtain ⟨S, hS, hmin⟩ := exists_min_image V.powerset f ⟨∅, empty_mem_powerset V⟩
  refine ⟨S, mem_powerset.1 hS, ?_⟩
  rw [← bernoulliMean_const p V (f S)]
  exact bernoulliMean_mono hp hp1 fun T hT => hmin T (mem_powerset.2 hT)

/-- **Some sample has a value that is at least the expectation.** -/
theorem exists_bernoulliMean_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (V : Finset α) (f : Finset α → ℝ) :
    ∃ S ⊆ V, bernoulliMean p V f ≤ f S := by
  obtain ⟨S, hS, hmax⟩ := exists_max_image V.powerset f ⟨∅, empty_mem_powerset V⟩
  refine ⟨S, mem_powerset.1 hS, ?_⟩
  rw [← bernoulliMean_const p V (f S)]
  exact bernoulliMean_mono hp hp1 fun T hT => hmax T (mem_powerset.2 hT)

/-- The expectation as a sum over the possible sizes of the sample. -/
theorem bernoulliMean_eq_sum_powersetCard (p : ℝ) (V : Finset α) (f : Finset α → ℝ) :
    bernoulliMean p V f =
      ∑ r ∈ range (#V + 1), p ^ r * (1 - p) ^ (#V - r) * ∑ S ∈ V.powersetCard r, f S := by
  rw [bernoulliMean, sum_powerset]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun S hS => by rw [(mem_powersetCard.1 hS).2]

/-- For `p = 1/2` the expectation is the average over all subsets. -/
theorem bernoulliMean_half (V : Finset α) (f : Finset α → ℝ) :
    bernoulliMean (1 / 2) V f = (∑ S ∈ V.powerset, f S) / 2 ^ #V := by
  rw [bernoulliMean, sum_div]
  refine sum_congr rfl fun S hS => ?_
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add,
    Nat.add_sub_cancel' (card_le_card (mem_powerset.1 hS)), one_div, inv_pow, div_eq_inv_mul]

/-! ### Single trials and independence -/

@[simp] theorem bernoulliMean_empty (p : ℝ) (f : Finset α → ℝ) : bernoulliMean p ∅ f = f ∅ := by
  simp [bernoulliMean]

variable [DecidableEq α] {a : α} {A B W : Finset α}

/-- **One trial**: the sample of `V ∪ {a}` contains `a` with probability `p`. -/
theorem bernoulliMean_insert (ha : a ∉ V) (p : ℝ) (f : Finset α → ℝ) :
    bernoulliMean p (insert a V) f =
      (1 - p) * bernoulliMean p V f + p * bernoulliMean p V fun S => f (insert a S) := by
  rw [bernoulliMean, sum_powerset_insert ha, bernoulliMean, bernoulliMean, mul_sum, mul_sum,
    card_insert_of_notMem ha]
  refine congrArg₂ _ (sum_congr rfl fun S hS => ?_) (sum_congr rfl fun S hS => ?_)
  · rw [Nat.succ_sub (card_le_card (mem_powerset.1 hS)), pow_succ]
    ring
  · rw [card_insert_of_notMem fun h => ha (mem_powerset.1 hS h), Nat.add_sub_add_right, pow_succ]
    ring

/-- **Independence**: the samples of two disjoint sets are drawn one after the other. -/
theorem bernoulliMean_union (h : Disjoint V W) (p : ℝ) (f : Finset α → ℝ) :
    bernoulliMean p (V ∪ W) f =
      bernoulliMean p V fun S => bernoulliMean p W fun T => f (S ∪ T) := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp
  | insert a V ha ih =>
    rw [disjoint_insert_left] at h
    rw [insert_union, bernoulliMean_insert (by simp [ha, h.1]), ih h.2, ih h.2,
      bernoulliMean_insert ha]
    simp only [insert_union]

/-- The expectation of a function that depends only on the trials in `A ⊆ V`. -/
theorem bernoulliMean_of_subset (hA : A ⊆ V) (h : ∀ S ⊆ V, f S = f (S ∩ A)) :
    bernoulliMean p V f = bernoulliMean p A f := by
  conv_lhs => rw [← union_sdiff_of_subset hA]
  rw [bernoulliMean_union disjoint_sdiff]
  refine bernoulliMean_congr fun S hS => ?_
  rw [← bernoulliMean_const p (V \ A) (f S)]
  refine bernoulliMean_congr fun T hT => ?_
  have hT' := subset_sdiff.1 hT
  rw [h _ (union_subset (hS.trans hA) hT'.1), union_inter_distrib_right, inter_eq_left.2 hS,
    disjoint_iff_inter_eq_empty.1 hT'.2, union_empty]

/-- The expectation of `|S| f S`, by the choice of an element of the sample. -/
theorem bernoulliMean_card_mul (p : ℝ) (V : Finset α) (f : Finset α → ℝ) :
    bernoulliMean p V (fun S => #S * f S) =
      p * ∑ a ∈ V, bernoulliMean p (V.erase a) fun S => f (insert a S) := by
  have h : ∀ S ⊆ V, (#S : ℝ) * f S = ∑ a ∈ V, if a ∈ S then f S else 0 := fun S hS => by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hS, sum_const, nsmul_eq_mul]
  rw [bernoulliMean_congr h, bernoulliMean_sum, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  conv_lhs => rw [← insert_erase ha]
  rw [bernoulliMean_insert (notMem_erase a V)]
  have h0 : bernoulliMean p (V.erase a) (fun S => if a ∈ S then f S else 0) = 0 := by
    refine (bernoulliMean_congr (g := fun _ => 0) fun S hS => ?_).trans (bernoulliMean_const _ _ _)
    exact ite_eq_right fun h => notMem_erase a V (hS h)
  simp [h0]

/-! ### Probabilities -/

omit [DecidableEq α] in
theorem bernoulliProb_eq_sum (p : ℝ) (V : Finset α) (P : Finset α → Prop) [DecidablePred P] :
    bernoulliProb p V P = ∑ S ∈ V.powerset with P S, p ^ #S * (1 - p) ^ (#V - #S) := by
  simp only [bernoulliProb, bernoulliMean, mul_ite, mul_one, mul_zero, sum_filter]

omit [DecidableEq α] in
theorem bernoulliProb_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (V : Finset α) (P : Finset α → Prop) :
    0 ≤ bernoulliProb p V P :=
  bernoulliMean_nonneg hp hp1 fun S _ => by split_ifs <;> norm_num

omit [DecidableEq α] in
theorem bernoulliProb_mono (hp : 0 ≤ p) (hp1 : p ≤ 1) {P Q : Finset α → Prop}
    (h : ∀ S ⊆ V, P S → Q S) : bernoulliProb p V P ≤ bernoulliProb p V Q :=
  bernoulliMean_mono hp hp1 fun S hS => by
    by_cases hP : P S
    · simp [hP, h S hS hP]
    · rw [ite_eq_right hP]
      split_ifs <;> norm_num

omit [DecidableEq α] in
theorem bernoulliProb_congr {P Q : Finset α → Prop} (h : ∀ S ⊆ V, P S ↔ Q S) :
    bernoulliProb p V P = bernoulliProb p V Q :=
  bernoulliMean_congr fun S hS => by
    by_cases hP : P S
    · simp [hP, (h S hS).1 hP]
    · simp [hP, mt (h S hS).2 hP]

omit [DecidableEq α] in
/-- The complementary event. -/
theorem bernoulliProb_not (p : ℝ) (V : Finset α) (P : Finset α → Prop) :
    bernoulliProb p V (fun S => ¬ P S) = 1 - bernoulliProb p V P := by
  rw [eq_sub_iff_add_eq, bernoulliProb, bernoulliProb, ← bernoulliMean_add,
    ← bernoulliMean_const p V 1]
  exact bernoulliMean_congr fun S _ => by by_cases h : P S <;> simp [h]

omit [DecidableEq α] in
/-- **The union bound.** -/
theorem bernoulliProb_exists_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (V : Finset α) (I : Finset ι)
    (P : ι → Finset α → Prop) :
    bernoulliProb p V (fun S => ∃ i ∈ I, P i S) ≤ ∑ i ∈ I, bernoulliProb p V (P i) := by
  classical
  simp only [bernoulliProb]
  rw [← bernoulliMean_sum]
  refine bernoulliMean_mono hp hp1 fun S _ => ?_
  have h0 : ∀ i ∈ I, (0 : ℝ) ≤ if P i S then 1 else 0 := fun i _ => by split_ifs <;> norm_num
  split_ifs with h
  · obtain ⟨i, hi, hP⟩ := h
    simpa [hP] using single_le_sum h0 hi
  · exact sum_nonneg h0

omit [DecidableEq α] in
/-- **The expected number of indices** with a random property is the sum of the probabilities. -/
theorem bernoulliMean_card_filter (p : ℝ) (V : Finset α) (I : Finset ι) (P : Finset α → ι → Prop)
    [∀ S, DecidablePred (P S)] :
    bernoulliMean p V (fun S => (#{i ∈ I | P S i} : ℝ)) =
      ∑ i ∈ I, bernoulliProb p V fun S => P S i := by
  classical
  simp only [bernoulliProb]
  rw [← bernoulliMean_sum]
  exact bernoulliMean_congr fun S _ => by 
    rw [card_filter]
    push_cast
    exact sum_congr rfl fun i _ => by split_ifs <;> rfl

/-- **The sample contains `A` and avoids `B`** with probability `p ^ |A| (1 - p) ^ |B|`, for
disjoint subsets `A, B` of `V`. -/
theorem bernoulliProb_subset_and_disjoint (hA : A ⊆ V) (hB : B ⊆ V) (hAB : Disjoint A B) (p : ℝ) :
    bernoulliProb p V (fun S => A ⊆ S ∧ Disjoint B S) = p ^ #A * (1 - p) ^ #B := by
  classical
  have h1 : ∀ S : Finset α, (A ⊆ S ∧ Disjoint B S) ↔ (A ⊆ S ∩ (A ∪ B) ∧ Disjoint B (S ∩ (A ∪ B))) :=
    fun S => by
      refine and_congr ⟨fun h => subset_inter h subset_union_left, fun h => h.trans
        inter_subset_left⟩ ⟨fun h => h.mono_right inter_subset_left, fun h => ?_⟩
      rw [disjoint_left] at h ⊢
      exact fun x hx hxS => h hx (mem_inter.2 ⟨hxS, mem_union_right _ hx⟩)
  rw [bernoulliProb, bernoulliMean_of_subset (union_subset hA hB)
    fun S _ => by simp only [← h1 S]; congr, bernoulliMean, sum_eq_single_of_mem A
      (mem_powerset.2 subset_union_left)]
  · rw [ite_eq_left ⟨subset_rfl, hAB.symm⟩, mul_one, card_union_of_disjoint hAB,
      Nat.add_sub_cancel_left]
  · intro S hS hSA
    rw [ite_eq_right, mul_zero]
    rintro ⟨h2, h3⟩
    refine hSA (Subset.antisymm (fun x hx => ?_) h2)
    exact (mem_union.1 (mem_powerset.1 hS hx)).resolve_right fun hxB => disjoint_left.1 h3 hxB hx

/-- The sample contains `A ⊆ V` with probability `p ^ |A|`. -/
theorem bernoulliProb_subset (hA : A ⊆ V) (p : ℝ) :
    bernoulliProb p V (fun S => A ⊆ S) = p ^ #A := by
  have h := bernoulliProb_subset_and_disjoint hA (empty_subset V) (disjoint_empty_right A) p
  simpa using h

/-- The sample avoids `B ⊆ V` with probability `(1 - p) ^ |B|`. -/
theorem bernoulliProb_disjoint (hB : B ⊆ V) (p : ℝ) :
    bernoulliProb p V (fun S => Disjoint B S) = (1 - p) ^ #B := by
  have h := bernoulliProb_subset_and_disjoint (empty_subset V) hB (disjoint_empty_left B) p
  simpa using h

/-! ### Samples of fixed size -/

/-- **Samples of size `r`**: for disjoint subsets `A, B` of `V` with `|A| ≤ r`, exactly
`C(|V| - |A| - |B|, r - |A|)` of the `C(|V|, r)` subsets of size `r` contain `A` and avoid `B`. -/
theorem card_filter_powersetCard_subset_and_disjoint (hA : A ⊆ V) (hB : B ⊆ V)
    (hAB : Disjoint A B) {r : ℕ} (hr : #A ≤ r) :
    #{S ∈ V.powersetCard r | A ⊆ S ∧ Disjoint B S} = (#V - #A - #B).choose (r - #A) := by
  have hc : #((V \ A) \ B) = #V - #A - #B := by
    rw [card_sdiff_of_subset (subset_sdiff.2 ⟨hB, hAB.symm⟩), card_sdiff_of_subset hA]
  rw [← hc, ← card_powersetCard]
  refine card_nbij' (fun S => S \ A) (fun T => T ∪ A) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 (mem_coe.1 hS)
    obtain ⟨h4, h5⟩ := mem_powersetCard.1 h1
    refine mem_coe.2 (mem_powersetCard.2
      ⟨subset_sdiff.2 ⟨sdiff_subset_sdiff h4 subset_rfl, ?_⟩, ?_⟩)
    · exact h3.symm.mono_left sdiff_subset
    · rw [card_sdiff_of_subset h2, h5]
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 (mem_coe.1 hT)
    obtain ⟨h3, h4⟩ := subset_sdiff.1 h1
    obtain ⟨h5, h6⟩ := subset_sdiff.1 h3
    refine mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨union_subset h5 hA, ?_⟩,
      subset_union_right, disjoint_union_right.2 ⟨h4.symm, hAB.symm⟩⟩)
    rw [card_union_of_disjoint h6, h2, Nat.sub_add_cancel hr]
  · intro S hS
    exact sdiff_union_of_subset (mem_filter.1 (mem_coe.1 hS)).2.1
  · intro T hT
    have h6 := (subset_sdiff.1 (subset_sdiff.1 (mem_powersetCard.1 (mem_coe.1 hT)).1).1).2
    exact union_sdiff_cancel_right h6

end TopComb.FiniteSample
