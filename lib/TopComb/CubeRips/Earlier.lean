module

public import TopComb.CubeRips.Bits

/-! # Earlier neighbors in binary order

The label of a one- or two-coordinate flip is a pair. A word
precedes the word being changed exactly when the larger member
of the pair labels a one-bit, as in Lemma 7 of arXiv:2103.01040.
-/

@[expose] public section
noncomputable section
namespace TopComb.CubeRips

open Finset Nat HammingVR

variable {n : ℕ} {x y : Word n} {a b : ℕ}

/-- Earlier neighbors of a word, in the graph at scale two. -/
def Earlier (x y : Word n) := ofBits y < ofBits x ∧ hammingDist x y ≤ 2

theorem Earlier.pos (h : Earlier x y) : 0 < hammingDist x y :=
  Nat.pos_of_ne_zero (hammingDist_ne_zero.mpr fun he => h.1.ne (congrArg ofBits he.symm))

private theorem earlier_iff (h : b < a) (he : label x y = {a,b}) :
    ofBits y < ofBits x ↔ a ∈ ones x := by
  cases a with
  | zero => omega
  | succ i =>
    have hm : i+1 ∈ label x y := by rw [he]; simp
    have hne := (mem_changes_bit i).mp ((mem_label _).mp hm |>.resolve_right
      (fun h' => by omega))
    have ht (j : ℕ) (hj : i < j) : (ofBits y).testBit j = (ofBits x).testBit j := by
      by_contra hn
      have : j+1 ∈ label x y := (mem_label _).mpr (.inl ((mem_changes_bit _).mpr (Ne.symm hn)))
      rw [he,mem_insert,mem_singleton] at this
      omega
    rw [mem_ones_succ]
    refine ⟨fun hl => ?_,fun hx => ?_⟩
    · by_contra hx
      have h₁ : (ofBits x).testBit i = false := Bool.eq_false_iff.mpr hx
      have h₂ : (ofBits y).testBit i = true := by grind
      exact hl.not_gt (Nat.lt_of_testBit i h₁ h₂ fun j hj => (ht j hj).symm)
    · exact Nat.lt_of_testBit i (Bool.eq_false_iff.mpr (fun hy => hne (hx.trans hy.symm))) hx ht

theorem Earlier.pair (h : Earlier x y) : ∃ a ∈ ones x, ∃ b < a, label x y = {a,b} := by
  have hl : #(label x y) = 2 := by
    unfold label
    split
    · rw [card_insert_of_notMem (zero_changes _ _),card_changes]
      omega
    rw [card_changes]
    have := h.pos
    have := h.2
    omega
  obtain ⟨i,j,hij,he⟩ := card_eq_two.mp hl
  rcases lt_or_gt_of_ne hij with ht|ht
  · rw [pair_comm] at he
    exact ⟨j,(earlier_iff ht he).mp h.1,i,ht,he⟩
  exact ⟨i,(earlier_iff ht he).mp h.1,j,ht,he⟩

/-- Flip the coordinates of a pair, with zero having no effect. -/
def flip (x : Word n) (a b : ℕ) : Word n :=
  flipOn x (univ.filter fun i => i.val+1 = a ∨ i.val+1 = b)

theorem flip_changes (h : b < a) (ha : a ≤ n) :
    changes x (flip x a b) = ({a,b} : Finset ℕ).erase 0 := by
  ext j
  rw [changes,flip,diffSet_flipOn,mem_image,mem_erase,mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨Nat.succ_ne_zero _,(mem_filter.mp hi).2⟩
  rintro ⟨hj,hj'⟩
  have h₁ : j - 1 < n := by omega
  have h₂ : j - 1 + 1 = j := by omega
  exact ⟨⟨j-1,h₁⟩,mem_filter.mpr ⟨mem_univ _,by simpa [h₂] using hj'⟩,h₂⟩

theorem realize (ha : a ∈ ones x) (hb : b < a) :
    Earlier x (flip x a b) ∧ label x (flip x a b) = {a,b} := by
  have h := pos_le ha
  have e := flip_changes (x := x) hb h.2
  have hl : label x (flip x a b) = {a,b} ∧ hammingDist x (flip x a b) ≤ 2 := by
    unfold label
    rw [← card_changes,e]
    by_cases hb0 : b = 0
    · subst b
      simp [h.1.ne,erase_eq_of_notMem,pair_comm]
    rw [erase_eq_of_notMem (by simp [h.1.ne,Ne.symm hb0])]
    simp [hb.ne']
  exact ⟨⟨(earlier_iff hb hl.1).mpr ha,hl.2⟩,hl.1⟩

end TopComb.CubeRips
