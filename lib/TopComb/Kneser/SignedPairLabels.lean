module

public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Labels of pairs of disjoint sets from a coloring of `k`-element sets

Let `c` be a coloring of the `k`-element subsets of an `n`-element set with the colors
`2k, 2k + 1, …, n`. J. Matoušek, *A combinatorial proof of Kneser's conjecture*, Combinatorica 24
(2004), 163–170, assigns to every pair `(A, B)` of disjoint subsets a label from `{±1, …, ±n}`
(`TopComb.pairLabel`). Fix a linear ordering of all subsets in which smaller sets come first.

* If `|A| + |B| ≤ 2k - 2` (Case I), the label is `|A| + |B| + 1` for `A ≥ B` and
  `-(|A| + |B| + 1)` for `A < B`.
* If `|A| + |B| ≥ 2k - 1` (Case II), the larger one of the two sets has at least `k` elements. The
  label is `c(A)` for `A > B` and `-c(B)` for `A < B`, where the color of a set with more than `k`
  elements is the color of its first `k` elements.

The label changes its sign if `A` and `B` are exchanged, except for `A = B = ∅`
(`TopComb.pairLabel_swap`). If `A₁ ⊆ A₂` and `B₁ ⊆ B₂` and the labels of `(A₁, B₁)` and
`(A₂, B₂)` are opposite, then there are two disjoint `k`-element sets of the same color
(`TopComb.exists_disjoint_eq_of_pairLabel_eq_neg`).
-/

@[expose] public section

open Finset

namespace TopComb

variable {n k : ℕ}

/-- The key of the linear ordering of the subsets of `{0, …, n - 1}` in which smaller sets come
first; sets of the same size are in the colexicographic order. -/
def sizeKey (A : Finset (Fin n)) : ℕ ×ₗ Colex (Finset (Fin n)) := toLex (#A, toColex A)

theorem sizeKey_injective : Function.Injective (sizeKey (n := n)) := fun A B h ↦ by
  have h1 : (#A, toColex A) = (#B, toColex B) := toLex.injective h
  exact toColex.injective (Prod.ext_iff.1 h1).2

theorem card_le_of_sizeKey_le {A B : Finset (Fin n)} (h : sizeKey A ≤ sizeKey B) : #A ≤ #B := by
  rcases Prod.Lex.toLex_le_toLex.1 h with h | h
  · exact h.le
  · exact h.1.le

/-- The first `k` elements of `A`. -/
def firstElements (k : ℕ) (A : Finset (Fin n)) : Finset (Fin n) := (A.sort.take k).toFinset

theorem firstElements_subset (k : ℕ) (A : Finset (Fin n)) : firstElements k A ⊆ A := fun x hx ↦ by
  have := List.mem_of_mem_take (List.mem_toFinset.1 hx)
  simpa using this

theorem card_firstElements {A : Finset (Fin n)} (h : k ≤ #A) : #(firstElements k A) = k := by
  rw [firstElements, List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup (A.sort_nodup _)),
    List.length_take, length_sort, min_eq_left h]

/-- The color of the first `k` elements of `A`, for `|A| ≥ k`. -/
def firstColor (c : {S : Finset (Fin n) // #S = k} → ℕ) (A : Finset (Fin n)) : ℕ :=
  if h : k ≤ #A then c ⟨firstElements k A, card_firstElements h⟩ else 0

/-- The label of a pair `(A, B)` of disjoint sets. -/
def pairLabel (c : {S : Finset (Fin n) // #S = k} → ℕ) (A B : Finset (Fin n)) : ℤ :=
  if #A + #B + 2 ≤ 2 * k then
    if sizeKey B ≤ sizeKey A then #A + #B + 1 else -(#A + #B + 1)
  else if sizeKey B < sizeKey A then firstColor c A else -firstColor c B

variable {c : {S : Finset (Fin n) // #S = k} → ℕ} {A B A₁ A₂ B₁ B₂ : Finset (Fin n)}

theorem pairLabel_empty (hk : 1 ≤ k) : pairLabel c ∅ ∅ = 1 := by
  rw [pairLabel, ite_eq_left (by simpa using (by omega : 2 ≤ 2 * k)), ite_eq_left le_rfl]
  simp

/-- Case I: the label is `±(|A| + |B| + 1)`. -/
theorem abs_pairLabel_of_le (h : #A + #B + 2 ≤ 2 * k) : |pairLabel c A B| = #A + #B + 1 := by
  rw [pairLabel, ite_eq_left h]
  split_ifs
  · exact abs_of_nonneg (by omega)
  · rw [abs_neg]
    exact abs_of_nonneg (by omega)

/-- Case II: the label is the color of a `k`-element subset of `A`, or minus the color of a
`k`-element subset of `B`. -/
theorem pairLabel_of_lt (h : 2 * k < #A + #B + 2) :
    (∃ S, S.1 ⊆ A ∧ pairLabel c A B = c S) ∨ ∃ S, S.1 ⊆ B ∧ pairLabel c A B = -c S := by
  rw [pairLabel, ite_eq_right h.not_ge]
  split_ifs with h1
  · have hA : k ≤ #A := by have := card_le_of_sizeKey_le h1.le; omega
    exact .inl ⟨⟨_, card_firstElements hA⟩, firstElements_subset k A, by
      rw [firstColor, dite_eq_left hA]⟩
  · have hB : k ≤ #B := by have := card_le_of_sizeKey_le (not_lt.1 h1); omega
    exact .inr ⟨⟨_, card_firstElements hB⟩, firstElements_subset k B, by
      rw [firstColor, dite_eq_left hB]⟩

/-- If the colors are `2k, …, n`, the labels lie in `{±1, …, ±n}`. -/
theorem pairLabel_range (hn : 2 * k ≤ n) (hc : ∀ S, 2 * k ≤ c S ∧ c S ≤ n) (hk : 1 ≤ k)
    (A B : Finset (Fin n)) : pairLabel c A B ≠ 0 ∧ |pairLabel c A B| ≤ n := by
  suffices 0 < |pairLabel c A B| ∧ |pairLabel c A B| ≤ n from ⟨abs_pos.1 this.1, this.2⟩
  rcases Nat.lt_or_ge (2 * k) (#A + #B + 2) with h | h
  · obtain ⟨S, h⟩ : ∃ S, |pairLabel c A B| = c S := by
      rcases pairLabel_of_lt (c := c) h with ⟨S, -, h⟩ | ⟨S, -, h⟩
      · exact ⟨S, by rw [h, Int.abs_natCast]⟩
      · exact ⟨S, by rw [h, abs_neg, Int.abs_natCast]⟩
    have := hc S
    omega
  · rw [abs_pairLabel_of_le h]
    omega

/-- The antipodal property: the label changes its sign if the two sets are exchanged. -/
theorem pairLabel_swap (hAB : Disjoint A B) (hne : (A ∪ B).Nonempty) :
    pairLabel c B A = -pairLabel c A B := by
  have hne' : sizeKey A ≠ sizeKey B := fun h ↦ by
    have h1 := sizeKey_injective h
    subst h1
    rw [disjoint_self.1 hAB] at hne
    simp at hne
  rw [pairLabel, pairLabel, Nat.add_comm #B, add_comm (#B : ℤ)]
  rcases hne'.lt_or_gt with h | h
  · rw [ite_eq_left h.le, ite_eq_left h, ite_eq_right h.not_ge, ite_eq_right h.not_gt]
    split_ifs <;> rw [neg_neg]
  · rw [ite_eq_left h.le, ite_eq_left h, ite_eq_right h.not_ge, ite_eq_right h.not_gt]
    split_ifs <;> rfl

/-- If `A₁ ⊆ A₂` and `B₁ ⊆ B₂` and the labels of the pairs `(A₁, B₁)` and `(A₂, B₂)` of disjoint
sets are opposite, then both belong to Case II, and two disjoint `k`-element sets have the same
color. -/
theorem exists_disjoint_eq_of_pairLabel_eq_neg (hk : 1 ≤ k) (hc : ∀ S, 2 * k ≤ c S)
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hAB : Disjoint A₂ B₂)
    (h : pairLabel c A₁ B₁ = -pairLabel c A₂ B₂) :
    ∃ S T, Disjoint S.1 T.1 ∧ c S = c T := by
  have habs : |pairLabel c A₁ B₁| = |pairLabel c A₂ B₂| := by rw [h, abs_neg]
  have h1 := card_le_card hA
  have h2 := card_le_card hB
  rcases Nat.lt_or_ge (2 * k) (#A₁ + #B₁ + 2) with hlt | hle
  · -- both pairs belong to Case II
    rcases pairLabel_of_lt (c := c) hlt with ⟨S, hS, hS'⟩ | ⟨S, hS, hS'⟩ <;>
      rcases pairLabel_of_lt (c := c) (A := A₂) (B := B₂) (by omega) with
        ⟨T, hT, hT'⟩ | ⟨T, hT, hT'⟩ <;> rw [hS', hT'] at h
    · have := hc S
      omega
    · exact ⟨S, T, hAB.mono (hS.trans hA) hT, by omega⟩
    · exact ⟨T, S, hAB.mono hT (hS.trans hB), by omega⟩
    · have := hc S
      omega
  · rw [abs_pairLabel_of_le hle] at habs
    rcases Nat.lt_or_ge (2 * k) (#A₂ + #B₂ + 2) with hlt | hle'
    · -- the absolute values of the labels are at most `2k - 1` and at least `2k`
      exfalso
      rcases pairLabel_of_lt (c := c) hlt with ⟨S, -, hS⟩ | ⟨S, -, hS⟩
      · rw [hS, Int.abs_natCast] at habs
        have := hc S
        omega
      · rw [hS, abs_neg, Int.abs_natCast] at habs
        have := hc S
        omega
    · -- in Case I the size of the pair can be read off from the label
      exfalso
      have h3 := abs_pairLabel_of_le (c := c) hle'
      rw [← habs] at h3
      obtain rfl := eq_of_subset_of_card_le hA (by omega)
      obtain rfl := eq_of_subset_of_card_le hB (by omega)
      have h4 := abs_pairLabel_of_le (c := c) hle
      have h5 : pairLabel c A₁ B₁ = 0 := by omega
      rw [h5] at h4
      simp at h4
      omega

end TopComb
