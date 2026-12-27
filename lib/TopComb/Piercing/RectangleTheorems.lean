module

public import TopComb.Piercing.RectangleDepth
public import TopComb.Piercing.RectanglePiercing

@[expose] public section

/-!
# A linear bound for piercing axis-parallel rectangles

For a finite family `F` of axis-parallel rectangles let `τ(F)` be the least number of points that
meet all members, and `ν(F)` the largest number of pairwise disjoint members. Then
`τ(F) ≤ c ν(F)` for a constant `c < 1.6 · 10¹¹`. This answers a question of A. Gyárfás and J. Lehel.
The proof uses the inequality `|F| ≤ A D ν(F)` for families of depth `D`
(`TopComb.Piercing.Rectangles.depthBound`).

* `TopComb.Piercing.Rectangles.exists_piercingNumber_le_mul_matchingNumber`: the inequality
  `τ(F) ≤ c ν(F)` for finite sets of rectangles.
* `TopComb.Piercing.Rectangles.exists_finset_card_le_mul`: the same without the numbers `τ` and
  `ν`, for indexed families.
* `TopComb.Piercing.Rectangles.exists_pairwiseDisjoint_or_exists_mem`: a family of more than
  `A (s - 1) (t - 1)` rectangles has `s` pairwise disjoint members or `t` members with a common
  point.

## References

* S. Zerbib, *A linear bound for piercing axis-parallel rectangles*, arXiv:2612.25000.
* A. Gyárfás, J. Lehel, *Covering and coloring problems for relatives of intervals*, Discrete Math.
  55 (1985), 167–180.
-/

namespace TopComb.Piercing.Rectangles

open Finset

/-- **A linear bound for piercing axis-parallel rectangles.** There is a constant `c < 1.6 · 10¹¹`
such that every finite set `𝓕` of axis-parallel rectangles is pierced by at most `c ν(𝓕)` points,
where `ν(𝓕)` is the largest number of pairwise disjoint elements. Theorem 1 of
arXiv:2612.25000. -/
theorem exists_piercingNumber_le_mul_matchingNumber :
    ∃ c : ℝ, c < 160000000000 ∧ ∀ 𝓕 : Finset (Set (ℝ × ℝ)), (∀ R ∈ 𝓕, IsRectangle R) →
      (piercingNumber (fun R : 𝓕 => (R : Set (ℝ × ℝ))) : ℝ) ≤
        c * matchingNumber fun R : 𝓕 => (R : Set (ℝ × ℝ)) :=
  depthBound.exists_constant (by norm_num)

/-- **A linear bound for piercing axis-parallel rectangles**, for indexed families: if no `k + 1`
members are pairwise disjoint, then some set of at most `1.6 · 10¹¹ k` points meets all members.
Theorem 1 of arXiv:2612.25000. -/
theorem exists_finset_card_le_mul {ι : Type*} [Fintype ι] {F : ι → Set (ℝ × ℝ)}
    (hF : ∀ i, IsRectangle (F i)) {k : ℕ} (hk : MatchingLE F k) :
    ∃ S : Finset (ℝ × ℝ), #S ≤ 160000000000 * k ∧ ∀ i, ∃ x ∈ S, x ∈ F i := by
  obtain ⟨S, hS, h⟩ := depthBound.exists_finset_card_le hF hk
  have h1 : (#S : ℝ) ≤ 160000000000 * k :=
    hS.trans (mul_le_mul_of_nonneg_right (piercingConstant_lt (by norm_num)).le k.cast_nonneg)
  exact ⟨S, by exact_mod_cast h1, h⟩

/-- A family of more than `A (s - 1) (t - 1)` axis-parallel rectangles, where `A = 1327104`, has `s`
pairwise disjoint members or `t` members with a common point. Corollary 3 of arXiv:2612.25000. -/
theorem exists_pairwiseDisjoint_or_exists_mem {ι : Type*} [Fintype ι] {F : ι → Set (ℝ × ℝ)}
    (hF : ∀ i, IsRectangle (F i)) {s t : ℕ}
    (h : 1327104 * (s - 1) * (t - 1) < Fintype.card ι) :
    (∃ I : Finset ι, #I = s ∧ (I : Set ι).PairwiseDisjoint F) ∨
      ∃ I : Finset ι, #I = t ∧ ∃ x, ∀ i ∈ I, x ∈ F i :=
  depthBound.exists_pairwiseDisjoint_or_exists_mem hF h

end TopComb.Piercing.Rectangles
