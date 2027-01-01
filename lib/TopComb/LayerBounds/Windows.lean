module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Max

/-!
# The threefold count in Lemma 6.1

The induction carries the two suffixes beginning at the previous and current
block starts. Their potential discounts the first layer of the current block.
This avoids indexing a separate list of blocks or distinguishing its last two entries.
-/

@[expose] public section

open Finset

namespace TopComb.LayerBounds

variable {α : Type*} [DecidableEq α]

/-- Labels occurring between two indices, inclusive. -/
def band (F : ℕ → Finset α) (s t : ℕ) := (Icc s t).biUnion F

variable {F : ℕ → Finset α} {D s t a b C ε p : ℕ} {x : α}

theorem band_spec : x ∈ band F s t ↔ ∃ i, (s ≤ i ∧ i ≤ t) ∧ x ∈ F i := by
  simp [band, mem_biUnion]

theorem band_left (hs : s ≤ D) : F s ⊆ band F s D :=
  fun _ hx => band_spec.mpr ⟨s, ⟨le_rfl, hs⟩, hx⟩

/-- Each layer has at least `a` labels. Occurrences of a label are contiguous. -/
structure Windows (F : ℕ → Finset α) (D a : ℕ) : Prop where
  /-- Size of each layer. -/
  size : ∀ s ≤ D, a ≤ (F s).card
  /-- The interval condition. -/
  mid : ∀ {i j k x}, i ≤ j → j ≤ k → k ≤ D → x ∈ F i → x ∈ F k → x ∈ F j

/-- No label from the new first layer occurs before the previous block. -/
def Separated (F : ℕ → Finset α) (p s : ℕ) :=
  ∀ ⦃i x⦄, x ∈ F i → x ∈ F s → p ≤ i

/-- A block length is charged against the union of its own and the preceding
block's labels. -/
def Charge (F : ℕ → Finset α) (D a b C ε : ℕ) :=
  ∀ {p s t x}, p ≤ s → s ≤ t → t ≤ D → Separated F p s → x ∈ F s → x ∈ F t →
    (∀ j ≤ D, x ∈ F j → j ≤ t) →
      b * (t - s + 1) + C * a ≤ C * (band F p t).card + ε * b

theorem Windows.last (h : Windows F D a) (ha : 0 < a) (hs : s ≤ D) :
    ∃ t, s ≤ t ∧ t ≤ D ∧ (∃ x ∈ F s, x ∈ F t) ∧
      ∀ j ≤ D, ∀ y ∈ F s, y ∈ F j → j ≤ t := by
  classical
  let P := (Icc s D).filter fun j => ∃ x ∈ F s, x ∈ F j
  have hn : P.Nonempty := by
    obtain ⟨x, hx⟩ := card_pos.mp (ha.trans_le (h.size s hs))
    exact ⟨s, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hs⟩, x, hx, hx⟩⟩
  obtain ⟨ht, hx⟩ := mem_filter.mp (P.max'_mem hn)
  obtain ⟨hst, htd⟩ := mem_Icc.mp ht
  refine ⟨_, hst, htd, hx, fun j hj y hy hy' => ?_⟩
  by_cases hjs : j < s
  · exact hjs.le.trans hst
  exact P.le_max' j (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hj⟩, y, hy, hy'⟩)

theorem Windows.inter (h : Windows F D a) (hp : p ≤ t) (ht : t < D) :
    (band F p t).card + (band F (t + 1) D).card ≤ (band F p D).card + (F (t + 1)).card := by
  have hu : band F p t ∪ band F (t + 1) D ⊆ band F p D := by
    intro x hx
    rcases mem_union.mp hx with hx | hx <;>
      obtain ⟨j, ⟨h₁, h₂⟩, hj⟩ := band_spec.mp hx <;>
      exact band_spec.mpr ⟨j, ⟨by omega, by omega⟩, hj⟩
  have hi : band F p t ∩ band F (t + 1) D ⊆ F (t + 1) := by
    intro x hx
    obtain ⟨hl, hr⟩ := mem_inter.mp hx
    obtain ⟨i, ⟨_, hit⟩, hi⟩ := band_spec.mp hl
    obtain ⟨j, ⟨htj, hj⟩, hx⟩ := band_spec.mp hr
    exact h.mid (by omega) htj hj hi hx
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card hu) (card_le_card hi)

theorem Windows.aux (h : Windows F D a) (ha : 0 < a)
    (cost : Charge F D a b C ε) (he : ε * b ≤ C * a)
    (hp : p ≤ s) (hs : s ≤ D) (hsep : Separated F p s) :
    b * (D - s + 1) + C * ((F s).card + (a + a)) ≤
      C * ((band F p D).card + ((band F s D).card + (band F s D).card)) + ε * b := by
  generalize hn : D - s = n
  induction n using Nat.strong_induction_on generalizing s p with
  | ind n ih =>
    obtain ⟨t, hst, ht, ⟨x, hx, hx'⟩, hmax⟩ := h.last ha hs
    have hc := cost hp hst ht hsep hx hx' (fun j hj => hmax j hj x hx)
    rcases ht.eq_or_lt with rfl | ht
    · have h₁ := Nat.mul_le_mul_left C (card_le_card (band_left (F := F) hs))
      have h₂ := Nat.mul_le_mul_left C (h.size _ hs)
      rw [← hn]
      simp only [Nat.mul_add] at hc ⊢
      omega
    have hsep' : Separated F s (t + 1) := by
      intro i y hiy hty
      by_contra! hi
      exact (Nat.lt_succ_self t).not_ge
        (hmax _ ht y (h.mid hi.le (by omega) ht hiy hty) hty)
    have ht' := ih (D - (t + 1)) (by omega) (s := t + 1) (p := s) (by omega) ht hsep' rfl
    have hj := Nat.mul_le_mul_left C (h.inter (hp.trans hst) ht)
    have hd : Disjoint (F s) (band F (t + 1) D) := by
      apply disjoint_left.mpr
      intro y hy hz
      obtain ⟨i, ⟨hi, hi'⟩, hiy⟩ := band_spec.mp hz
      exact (Nat.not_le_of_lt hi) (hmax _ hi' y hy hiy)
    have hu : F s ∪ band F (t + 1) D ⊆ band F s D := by
      refine union_subset (band_left hs) ?_
      intro y hy
      obtain ⟨i, ⟨hi, hi'⟩, hiy⟩ := band_spec.mp hy
      exact band_spec.mpr ⟨i, ⟨by omega, hi'⟩, hiy⟩
    have hk := Nat.mul_le_mul_left C (card_le_card hu)
    rw [card_union_of_disjoint hd] at hk
    rw [show n + 1 = (t - s + 1) + (D - (t + 1) + 1) by omega, Nat.mul_add]
    simp only [Nat.mul_add] at ht' hj hk hc ⊢
    omega

/-- Threefold count with the endpoint saving and either additive constant. -/
theorem Windows.bound (h : Windows F D a) (ha : 0 < a)
    (cost : Charge F D a b C ε) (he : ε * b ≤ C * a) :
    b * (D + 1) + 3 * (C * a) ≤ 3 * (C * (band F 0 D).card) + ε * b := by
  have hg := h.aux ha cost he (p := 0) le_rfl (Nat.zero_le D) (fun _ _ _ _ => Nat.zero_le _)
  have hl := Nat.mul_le_mul_left C (h.size _ (Nat.zero_le D))
  simp only [Nat.mul_add, Nat.sub_zero] at hg ⊢
  omega

end TopComb.LayerBounds
