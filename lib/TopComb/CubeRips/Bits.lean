module

public import TopComb.Rips.Hamming
public import Mathlib.Data.Nat.Bitwise
public import Batteries.Data.Nat.Lemmas

/-! # Bit positions and pair labels in arXiv:2103.01040

Coordinates are numbered from one. Number zero is reserved for
padding a singleton flip to a pair. The Hamming distance between
two earlier neighbors is at most two exactly when their labels meet.
-/

@[expose] public section
noncomputable section
namespace TopComb.CubeRips

open Finset HammingVR Nat

/-- A binary word with the least significant coordinate first. -/
abbrev Word (n : ℕ) := Fin n → Bool

variable {n : ℕ} {x y z : Word n}

/-- Positions of the ones in a word, shifted by one. -/
def ones (x : Word n) : Finset ℕ :=
  (univ.filter fun i => x i).image fun i => i.val + 1

theorem mem_ones (a : ℕ) : a ∈ ones x ↔ ∃ i : Fin n, x i = true ∧ i.val + 1 = a := by
  simp [ones]

theorem mem_ones_succ (a : ℕ) : a+1 ∈ ones x ↔ (ofBits x).testBit a = true := by
  rw [mem_ones]
  constructor
  · rintro ⟨i,hi,he⟩
    rw [← Nat.succ.inj he,testBit_ofBits_lt _ _ i.isLt]
    exact hi
  intro h
  have ha : a < n := by
    by_contra! hn
    rw [testBit_ofBits_ge _ _ hn] at h
    contradiction
  exact ⟨⟨a,ha⟩,(testBit_ofBits_lt _ _ ha).symm.trans h,rfl⟩

theorem pos_le {a : ℕ} (ha : a ∈ ones x) : 0 < a ∧ a ≤ n := by
  obtain ⟨i,_,rfl⟩ := (mem_ones _).mp ha
  exact ⟨Nat.succ_pos _,i.isLt⟩

theorem value_injective : Function.Injective (ofBits (n := n)) := by
  intro x y h
  funext i
  rw [← testBit_ofBits_lt x _ i.isLt,h,testBit_ofBits_lt y _ i.isLt]

theorem ones_nonempty (hx : 0 < ofBits x) : (ones x).Nonempty := by
  by_contra h
  have he : ofBits x = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    exact Bool.eq_false_iff.mpr fun hm => h ⟨_,(mem_ones_succ i).mpr hm⟩
  omega

/-- Positions on which two words differ, in one-based numbering. -/
def changes (x y : Word n) := (diffSet x y).image fun i => i.val + 1

theorem card_changes (x y : Word n) : #(changes x y) = hammingDist x y :=
  (card_image_of_injective _ (fun _ _ h => Fin.ext (Nat.succ.inj h))).trans
    (card_diffSet x y)

@[simp] theorem zero_changes (x y : Word n) : 0 ∉ changes x y := by simp [changes]

theorem mem_changes (i : Fin n) : i.val + 1 ∈ changes x y ↔ x i ≠ y i := by
  rw [← mem_diffSet,changes]
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    exact (show j = i from Fin.ext (Nat.succ.inj he)) ▸ hj
  exact fun h => mem_image_of_mem _ h

theorem mem_changes_bit (a : ℕ) :
    a+1 ∈ changes x y ↔ (ofBits x).testBit a ≠ (ofBits y).testBit a := by
  rcases lt_or_ge a n with ha|ha
  · rw [testBit_ofBits_lt _ _ ha,testBit_ofBits_lt _ _ ha]
    exact mem_changes ⟨a,ha⟩
  rw [testBit_ofBits_ge _ _ ha,testBit_ofBits_ge _ _ ha]
  simp only [ne_eq,not_true_eq_false,iff_false]
  intro h
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  change i.val + 1 = a + 1 at hi
  omega

theorem changes_inj (x : Word n) : Function.Injective (changes x) := by
  intro y z h
  funext i
  have hh : x i ≠ y i ↔ x i ≠ z i := by rw [← mem_changes,h,mem_changes]
  revert hh
  cases x i <;> cases y i <;> cases z i <;> decide

/-- Pair labelling of both kinds of flips. -/
def label (x y : Word n) : Finset ℕ :=
  if hammingDist x y = 1 then insert 0 (changes x y) else changes x y

theorem mem_label (a : ℕ) :
    a ∈ label x y ↔ a ∈ changes x y ∨ a = 0 ∧ hammingDist x y = 1 := by
  unfold label
  split <;> simp_all [or_comm]

theorem label_inj (x : Word n) : Function.Injective (label x) := by
  intro y z h
  apply changes_inj x
  ext i
  by_cases hi : i = 0
  · simp [hi]
  have := Finset.ext_iff.mp h i
  simpa [mem_label,hi] using this

theorem distance_eq (x y z : Word n) :
    hammingDist y z + 2 * #(changes x y ∩ changes x z) = hammingDist x y + hammingDist x z := by
  have he : changes y z = (changes x y ∪ changes x z) \ (changes x y ∩ changes x z) := by
    ext i
    cases i with
    | zero => simp
    | succ i =>
      simp only [mem_sdiff,mem_union,mem_inter,mem_changes_bit]
      cases (ofBits x).testBit i <;> cases (ofBits y).testBit i <;>
        cases (ofBits z).testBit i <;> decide
  have hs : changes x y ∩ changes x z ⊆ changes x y ∪ changes x z :=
    inter_subset_left.trans subset_union_left
  rw [← card_changes,← card_changes x y,← card_changes x z,he]
  have := card_sdiff_add_card_eq_card hs
  have := card_union_add_card_inter (changes x y) (changes x z)
  omega

theorem close_iff (h₁ : 0 < hammingDist x y) (h₂ : 0 < hammingDist x z)
    (h₃ : hammingDist x y ≤ 2) (h₄ : hammingDist x z ≤ 2) :
    hammingDist y z ≤ 2 ↔ ∃ i ∈ label x y, i ∈ label x z := by
  have he := distance_eq x y z
  constructor
  · intro h
    by_cases hc : 0 < #(changes x y ∩ changes x z)
    · obtain ⟨i,hi⟩ := card_pos.mp hc
      exact ⟨i,(mem_label i).mpr (.inl (mem_inter.mp hi).1),
        (mem_label i).mpr (.inl (mem_inter.mp hi).2)⟩
    exact ⟨0,(mem_label _).mpr (.inr ⟨rfl,by omega⟩),(mem_label _).mpr (.inr ⟨rfl,by omega⟩)⟩
  rintro ⟨i,hi,hj⟩
  by_cases h : i = 0
  · simp [h,mem_label] at hi hj
    omega
  have hi' : i ∈ changes x y := by simpa [mem_label,h] using hi
  have hj' : i ∈ changes x z := by simpa [mem_label,h] using hj
  have := card_pos.mpr ⟨i,mem_inter.mpr ⟨hi',hj'⟩⟩
  omega

end TopComb.CubeRips
