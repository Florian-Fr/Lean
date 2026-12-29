module

public import Mathlib.Algebra.Group.Embedding
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Contents with many equal labels

The labels are natural numbers. For a multiset `α` of labels, `paddedContent k α` is the multiset
with `k` elements that arises from `α` by adding one to all labels and by adding copies of the label
zero. For fixed `α` and growing `k`, a representation of the symmetric group on `k` letters is
studied through its invariants under the stabilizers of the labellings with the content
`paddedContent k α`.

A function on multisets of labels is padded bounded with exponent `d` if, for every `α`, its value
on the multiset with `j` copies of zero is bounded by a multiple of the number of ways to write `j`
as an ordered sum of `card α + d` natural numbers. For `card α + d ≥ 1` this means that the values
lie in `O(k ^ (card α + d - 1))`.

## Main definitions

* `TopComb.GraphAsymptotics.padZeros j α`, `TopComb.GraphAsymptotics.paddedContent k α`: the
  multisets of labels with `j` zeros, and with `k` elements.
* `TopComb.GraphAsymptotics.IsPaddedBounded d a`: the bound on the values of `a`.

## Main results

* `TopComb.GraphAsymptotics.sum_toFinset_padZeros`: the sum over all ways to remove one label.
* `TopComb.GraphAsymptotics.IsPaddedBounded.shift`: the shift preserves the bound for `d ≥ 1`.
* `TopComb.GraphAsymptotics.isPaddedBounded_of_recursion`: a function has exponent `d + 1` if the
  function minus its shift has exponent `d`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 5.
-/

@[expose] public section

open Multiset

namespace TopComb.GraphAsymptotics

variable {j k d d' : ℕ} {α β : Multiset ℕ} {a b : Multiset ℕ → ℕ}

/-! ### The contents -/

/-- The multiset with `j` copies of the label zero and with the labels of `α`, increased by one. -/
def padZeros (j : ℕ) (α : Multiset ℕ) : Multiset ℕ := replicate j 0 + α.map (· + 1)

/-- **The content with `k` elements for a multiset `α`**: the labels of `α`, increased by one, and
copies of the label zero. -/
def paddedContent (k : ℕ) (α : Multiset ℕ) : Multiset ℕ := padZeros (k - card α) α

theorem paddedContent_eq (k : ℕ) (α : Multiset ℕ) :
    paddedContent k α = replicate (k - card α) 0 + α.map (· + 1) := rfl

@[simp] theorem card_padZeros (j : ℕ) (α : Multiset ℕ) : card (padZeros j α) = j + card α := by
  simp [padZeros]

theorem card_paddedContent (h : card α ≤ k) : card (paddedContent k α) = k := by
  rw [paddedContent, card_padZeros, Nat.sub_add_cancel h]

@[simp] theorem count_zero_padZeros (j : ℕ) (α : Multiset ℕ) : count 0 (padZeros j α) = j := by
  rw [padZeros, count_add, count_replicate_self, count_eq_zero_of_notMem, add_zero]
  simp

@[simp] theorem count_succ_padZeros (j l : ℕ) (α : Multiset ℕ) :
    count (l + 1) (padZeros j α) = count l α := by
  rw [padZeros, count_add, count_replicate, ite_eq_right (Nat.succ_ne_zero l).symm, zero_add,
    count_map_eq_count' _ _ (add_left_injective 1)]

theorem padZeros_succ (j : ℕ) (α : Multiset ℕ) : padZeros (j + 1) α = 0 ::ₘ padZeros j α := by
  rw [padZeros, replicate_succ, cons_add, padZeros]

theorem padZeros_cons (j l : ℕ) (α : Multiset ℕ) :
    padZeros j (l ::ₘ α) = (l + 1) ::ₘ padZeros j α := by
  rw [padZeros, map_cons, add_cons, padZeros]

@[simp] theorem padZeros_zero_zero : padZeros 0 0 = 0 := rfl

theorem padZeros_add (j k : ℕ) (α β : Multiset ℕ) :
    padZeros (j + k) (α + β) = padZeros j α + padZeros k β := by
  rw [padZeros, padZeros, padZeros, replicate_add, map_add, add_add_add_comm]

/-- Every multiset of labels has the form `padZeros j α`. -/
theorem exists_padZeros_eq (c : Multiset ℕ) : ∃ j α, padZeros j α = c := by
  induction c using Multiset.induction_on with
  | empty => exact ⟨0, 0, rfl⟩
  | cons l c ih =>
    obtain ⟨j, α, rfl⟩ := ih
    cases l with
    | zero => exact ⟨j + 1, α, padZeros_succ j α⟩
    | succ l => exact ⟨j, l ::ₘ α, padZeros_cons j l α⟩

theorem padZeros_inj : padZeros j α = padZeros k β ↔ j = k ∧ α = β := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
  · rw [← count_zero_padZeros j α, h, count_zero_padZeros]
  · ext l
    rw [← count_succ_padZeros j l α, h, count_succ_padZeros]

theorem erase_zero_padZeros (j : ℕ) (α : Multiset ℕ) :
    (padZeros (j + 1) α).erase 0 = padZeros j α := by rw [padZeros_succ, erase_cons_head]

theorem erase_succ_padZeros (j : ℕ) {l : ℕ} (h : l ∈ α) :
    (padZeros j α).erase (l + 1) = padZeros j (α.erase l) := by
  obtain ⟨β, rfl⟩ := exists_cons_of_mem h
  rw [padZeros_cons, erase_cons_head, erase_cons_head]

/-- **The sum over all ways to remove one label** from a content with `j` zeros. -/
theorem sum_toFinset_padZeros {A : Type*} [AddCommMonoid A] (f : Multiset ℕ → A) (j : ℕ)
    (α : Multiset ℕ) : ∑ l ∈ (padZeros j α).toFinset, f ((padZeros j α).erase l) =
      (if j = 0 then 0 else f (padZeros (j - 1) α)) +
        ∑ l ∈ α.toFinset, f (padZeros j (α.erase l)) := by
  have h1 : ∑ l ∈ (α.toFinset.map (addRightEmbedding 1)), f ((padZeros j α).erase l) =
      ∑ l ∈ α.toFinset, f (padZeros j (α.erase l)) := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun l hl => congrArg f (erase_succ_padZeros j (mem_toFinset.1 hl))
  have h2 : (0 : ℕ) ∉ α.toFinset.map (addRightEmbedding 1) := by simp
  cases j with
  | zero =>
    rw [ite_eq_left rfl, zero_add, ← h1]
    refine Finset.sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
    simp [padZeros]
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero j), ← h1, Nat.add_sub_cancel, ← erase_zero_padZeros j α,
      ← Finset.sum_insert (f := fun l => f ((padZeros (j + 1) α).erase l)) h2]
    refine Finset.sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
    rw [mem_toFinset, padZeros_succ, mem_cons, Finset.mem_insert, padZeros, mem_add]
    simp only [mem_replicate, mem_map, Finset.mem_map, mem_toFinset, addRightEmbedding_apply]
    tauto

/-! ### Bounded functions -/

/-- **The bound on the values of a function on multisets of labels**: for every `α` there is a
constant `C` such that the value on the multiset with `j` zeros is at most `C` times the number of
ways to write `j` as an ordered sum of `card α + d` natural numbers. For `card α + d ≥ 1`, the
values are `O(j ^ (card α + d - 1))`, and for `card α + d = 0` they vanish for `j ≥ 1`. -/
def IsPaddedBounded (d : ℕ) (a : Multiset ℕ → ℕ) : Prop :=
  ∀ α, ∃ C, ∀ j, a (padZeros j α) ≤ C * (card α + d).multichoose j

theorem multichoose_le_multichoose_left (h : d ≤ d') (j : ℕ) :
    d.multichoose j ≤ d'.multichoose j := by
  induction h with
  | refl => rfl
  | @step d' _ ih =>
    refine ih.trans ?_
    cases j with
    | zero => simp
    | succ j => rw [Nat.multichoose_succ_succ]; exact Nat.le_add_right _ _

theorem multichoose_pos (h : 1 ≤ d) (j : ℕ) : 0 < d.multichoose j :=
  (Nat.one_pos.trans_eq (Nat.multichoose_one j).symm).trans_le
    (multichoose_le_multichoose_left h j)

theorem multichoose_le_succ_right (h : 1 ≤ d) (j : ℕ) :
    d.multichoose j ≤ d.multichoose (j + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.multichoose_succ_succ]
  exact Nat.le_add_left _ _

namespace IsPaddedBounded

theorem mono (hb : IsPaddedBounded d b) (h : ∀ c, a c ≤ b c) : IsPaddedBounded d a := fun α =>
  (hb α).imp fun _ hC j => (h _).trans (hC j)

theorem of_le (ha : IsPaddedBounded d a) (h : d ≤ d') : IsPaddedBounded d' a := fun α =>
  (ha α).imp fun _ hC j => (hC j).trans
    (Nat.mul_le_mul_left _ (multichoose_le_multichoose_left (Nat.add_le_add_left h _) j))

theorem zero : IsPaddedBounded d fun _ => 0 := fun _ => ⟨0, fun _ => Nat.zero_le _⟩

theorem add (ha : IsPaddedBounded d a) (hb : IsPaddedBounded d b) :
    IsPaddedBounded d fun c => a c + b c := fun α => by
  obtain ⟨C, hC⟩ := ha α
  obtain ⟨D, hD⟩ := hb α
  exact ⟨C + D, fun j => (add_le_add (hC j) (hD j)).trans_eq (add_mul _ _ _).symm⟩

theorem const_mul (r : ℕ) (ha : IsPaddedBounded d a) : IsPaddedBounded d fun c => r * a c :=
  fun α => by
  obtain ⟨C, hC⟩ := ha α
  exact ⟨r * C, fun j => (Nat.mul_le_mul_left r (hC j)).trans_eq (mul_assoc _ _ _).symm⟩

theorem sum {ι : Type*} (s : Finset ι) {a : ι → Multiset ℕ → ℕ}
    (h : ∀ i ∈ s, IsPaddedBounded d (a i)) : IsPaddedBounded d fun c => ∑ i ∈ s, a i c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun i' hi' => h i' (Finset.mem_insert_of_mem hi'))

/-- The sum over all ways to remove one label of `α`, with a fixed number of zeros. -/
theorem exists_sum_erase_le (ha : IsPaddedBounded (d + 1) a) (α : Multiset ℕ) :
    ∃ C, ∀ j, ∑ l ∈ α.toFinset, a (padZeros j (α.erase l)) ≤ C * (card α + d).multichoose j := by
  choose C hC using ha
  refine ⟨∑ l ∈ α.toFinset, C (α.erase l), fun j => ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => (hC _ j).trans_eq ?_
  have h1 := card_erase_add_one (mem_toFinset.1 hl)
  rw [show card (α.erase l) + (d + 1) = card α + d by omega]

/-- **The shift** `a ↦ (c ↦ ∑ a (c - l))`, with the sum over the different labels `l` in `c`,
preserves the bound for `d ≥ 1`. -/
theorem shift (hd : 1 ≤ d) (ha : IsPaddedBounded d a) :
    IsPaddedBounded d fun c => ∑ l ∈ c.toFinset, a (c.erase l) := fun α => by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨C, hC⟩ := ha α
  obtain ⟨D, hD⟩ := ha.exists_sum_erase_le α
  refine ⟨C + D, fun j => (sum_toFinset_padZeros a j α).trans_le ?_⟩
  rw [add_mul]
  refine add_le_add ?_ ((hD j).trans
    (Nat.mul_le_mul_left _ (multichoose_le_multichoose_left (by omega) j)))
  split_ifs with h
  · exact Nat.zero_le _
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    exact (hC j).trans (Nat.mul_le_mul_left _ (multichoose_le_succ_right (by omega) j))

end IsPaddedBounded

/-- **The integration of a bound.** If `a c` is at most the sum of `b c` and of the values of `a` on
the contents that arise from `c` by the removal of one label, and if `b` is bounded with the
exponent `d`, then `a` is bounded with the exponent `d + 1`. -/
theorem isPaddedBounded_of_recursion (hb : IsPaddedBounded d b)
    (h : ∀ c, a c ≤ b c + ∑ l ∈ c.toFinset, a (c.erase l)) : IsPaddedBounded (d + 1) a := by
  intro α
  induction hn : card α generalizing α with
  | zero =>
    obtain rfl := card_eq_zero.1 hn
    obtain ⟨C, hC⟩ := hb 0
    refine ⟨C, fun j => ?_⟩
    have h1 (j : ℕ) := h (padZeros j 0)
    simp only [sum_toFinset_padZeros a, toFinset_zero, Finset.sum_empty, add_zero] at h1
    simp only [card_zero, zero_add] at hC ⊢
    induction j with
    | zero => simpa using (h1 0).trans (Nat.add_le_add_right (hC 0) _)
    | succ j ih =>
      rw [Nat.multichoose_succ_succ, mul_add]
      exact (h1 (j + 1)).trans (add_le_add (hC _) (by simpa using ih))
  | succ n ihn =>
    obtain ⟨C, hC⟩ := hb α
    have h2 : ∀ l ∈ α.toFinset, ∃ D, ∀ j, a (padZeros j (α.erase l)) ≤
        D * (card α + d).multichoose j := fun l hl => by
      have h3 := card_erase_add_one (mem_toFinset.1 hl)
      obtain ⟨D, hD⟩ := ihn (α.erase l) (by omega)
      exact ⟨D, fun j => (hD j).trans_eq (by rw [show n + (d + 1) = card α + d by omega])⟩
    choose! D hD using h2
    refine ⟨C + ∑ l ∈ α.toFinset, D l, fun j => ?_⟩
    have h1 (j : ℕ) := h (padZeros j α)
    simp only [sum_toFinset_padZeros a] at h1
    have h4 (j : ℕ) : ∑ l ∈ α.toFinset, a (padZeros j (α.erase l)) ≤
        (∑ l ∈ α.toFinset, D l) * (card α + d).multichoose j :=
      (Finset.sum_le_sum fun l hl => hD l hl j).trans_eq (Finset.sum_mul _ _ _).symm
    rw [show n + 1 + (d + 1) = card α + d + 1 by omega]
    induction j with
    | zero =>
      have h5 := h1 0
      have h6 := h4 0
      have h7 := hC 0
      simp only [Nat.multichoose_zero_right, mul_one, ite_true, zero_add] at *
      omega
    | succ j ih =>
      have h5 := h1 (j + 1)
      have h6 := h4 (j + 1)
      have h7 := hC (j + 1)
      rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel] at h5
      rw [Nat.multichoose_succ_succ, mul_add]
      refine h5.trans ?_
      simp only [add_mul] at ih ⊢
      omega

end TopComb.GraphAsymptotics
