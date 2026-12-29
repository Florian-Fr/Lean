module

public import TopComb.Pseudolines.FirstCrossings
import Mathlib.Order.Interval.Finset.Fin

/-!
# Encoding of simple arrangements of pseudolines by matrices

A simple arrangement of `n` pseudolines, numbered from bottom to top on the left, is encoded by a
matrix with `n` rows and `n` columns of zeros and ones. The entry in row `i` and column `j` is `1`
if the `j`-th crossing from the left on the pseudoline `i` is with a pseudoline whose number is
larger than `i`. There are `n - 1` crossings on each pseudoline, so the last column is zero. The
matrix determines the affine isomorphism class. This encoding is due to S. Felsner.

Rows and columns are numbered from `0` here. The number of a crossing on `i` is the number of the
crossings on `i` to the left of it.

## Main definitions

* `TopComb.Pseudolines.encodingMatrix f`: the matrix of the arrangement `f`.

## Main results

* `TopComb.Pseudolines.affinelyIsomorphic_iff_encodingMatrix_eq`: **two simple arrangements are
  affinely isomorphic if and only if their matrices are equal**.
* `TopComb.Pseudolines.card_encodingMatrix_row`: row `i` has `n - 1 - i` ones, in the first `n - 1`
  columns.

## References

* S. Felsner, *On the number of arrangements of pseudolines*, Discrete Comput. Geom. 18 (1997),
  257–267.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.2.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Pseudolines

variable {n : ℕ} {f g : Fin n → ℝ → ℝ}

open Classical in
/-- **The matrix of an arrangement of pseudolines.** The entry in row `i` and column `j` tells
whether a pseudoline with a number larger than `i` passes through a crossing on `i` that has exactly
`j` crossings on `i` to the left of it. -/
def encodingMatrix (f : Fin n → ℝ → ℝ) (i j : Fin n) : Bool :=
  decide (∃ k, i < k ∧ #{l | l ≠ i ∧ crossing f i l < crossing f i k} = (j : ℕ))

theorem encodingMatrix_eq_true_iff {i j : Fin n} : encodingMatrix f i j = true ↔
    ∃ k, i < k ∧ #{l | l ≠ i ∧ crossing f i l < crossing f i k} = (j : ℕ) := by
  rw [encodingMatrix, decide_eq_true_iff]

/-- The number of the crossings to the left of a crossing is smaller than `n - 1`. -/
theorem card_crossing_lt (f : Fin n → ℝ → ℝ) {i k : Fin n} (hk : k ≠ i) :
    #{l | l ≠ i ∧ crossing f i l < crossing f i k} < n - 1 := by
  have h1 : (univ.filter fun l => l ≠ i ∧ crossing f i l < crossing f i k) ⊂ univ.erase i := by
    refine (ssubset_iff_of_subset fun l hl => ?_).2 ⟨k, by simpa using hk, by simp⟩
    simpa using (mem_filter.1 hl).2.1
  simpa using card_lt_card h1

/-- Isomorphic arrangements have the same matrix. -/
theorem AffinelyIsomorphic.encodingMatrix_eq (h : AffinelyIsomorphic f g) :
    encodingMatrix f = encodingMatrix g := by
  rw [affinelyIsomorphic_iff] at h
  funext i j
  rw [Bool.eq_iff_iff, encodingMatrix_eq_true_iff, encodingMatrix_eq_true_iff]
  refine exists_congr fun k => and_congr_right fun hk => ?_
  rw [filter_congr fun l _ => and_congr_right fun hl => lt_iff_lt_of_le_iff_le (h i k l hk.ne' hl)]

/-- The first remaining crossing on `i` in terms of the numbers of the crossings to the left. The
set `R` contains the pseudolines whose crossings with `i` have not been passed. -/
private theorem exists_isFirstCrossing_iff {X : Fin n → Fin n → ℝ} {i : Fin n} {R : Finset (Fin n)}
    (hR : ∀ k ∈ R, k ≠ i) (hX : ∀ k ∈ R, ∀ j ∉ R, j ≠ i → X i j < X i k) :
    (∃ k, IsFirstCrossing X i R k ∧ i < k) ↔
      ∃ k, i < k ∧ #{l | l ≠ i ∧ X i l < X i k} = #{l | l ≠ i ∧ l ∉ R} := by
  constructor
  · rintro ⟨k, ⟨hk, h⟩, hik⟩
    refine ⟨k, hik, congrArg card (filter_congr fun l _ => and_congr_right fun hl => ?_)⟩
    exact ⟨fun h1 h2 => (h l h2).not_gt h1, fun h1 => hX k hk l h1 hl⟩
  · rintro ⟨k, hik, h⟩
    have hk : k ∈ R := by
      by_contra hk
      refine (card_lt_card ((ssubset_iff_of_subset fun l hl => ?_).2 ⟨k, ?_, ?_⟩)).ne h
      · obtain ⟨-, h1, h2⟩ := mem_filter.1 hl
        exact mem_filter.2 ⟨mem_univ l, h1, fun h3 => (hX l h3 k hk hik.ne').asymm h2⟩
      · exact mem_filter.2 ⟨mem_univ k, hik.ne', hk⟩
      · simp
    refine ⟨k, ⟨hk, fun l hl => ?_⟩, hik⟩
    by_contra h1
    refine (card_lt_card ((ssubset_iff_of_subset fun l hl => ?_).2 ⟨l, ?_, ?_⟩)).ne h.symm
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hl
      exact mem_filter.2 ⟨mem_univ l, h1, hX k hk l h2 h1⟩
    · exact mem_filter.2 ⟨mem_univ l, hR l hl, not_le.1 h1⟩
    · simp [hl]

/-- In a simple arrangement the first remaining crossing on `i` is with a smaller number if it is
not with a larger one. -/
private theorem exists_isFirstCrossing_lt_iff (hf : IsPseudolineArrangement f) (hs : IsSimple f)
    {i : Fin n} {R : Finset (Fin n)} (hR : ∀ k ∈ R, k ≠ i) (hR0 : R.Nonempty) :
    (∃ k, IsFirstCrossing (crossing f) i R k ∧ k < i) ↔
      ¬∃ k, IsFirstCrossing (crossing f) i R k ∧ i < k := by
  constructor
  · rintro ⟨k, hk, hki⟩ ⟨l, hl, hil⟩
    exact hs.crossing_ne hf hki.ne' hil.ne (hki.trans hil).ne (hk.eq hl)
  · intro h
    obtain ⟨k, hk⟩ := exists_isFirstCrossing (crossing f) i hR0
    exact ⟨k, hk, (hR k hk.1).lt_or_gt.resolve_right fun h1 => h ⟨k, hk, h1⟩⟩

/-- **Felsner's encoding**: two simple arrangements of `n` pseudolines are affinely isomorphic if
and only if their matrices are equal. -/
theorem affinelyIsomorphic_iff_encodingMatrix_eq (hf : IsPseudolineArrangement f) (hfs : IsSimple f)
    (hg : IsPseudolineArrangement g) (hgs : IsSimple g) :
    AffinelyIsomorphic f g ↔ encodingMatrix f = encodingMatrix g := by
  refine ⟨AffinelyIsomorphic.encodingMatrix_eq, fun h => affinelyIsomorphic_iff.2 ?_⟩
  let P : Fin n → Finset (Fin n) → Prop := fun i R => (∀ k ∈ R, k ≠ i) ∧
    (∀ k ∈ R, ∀ j ∉ R, j ≠ i → crossing f i j < crossing f i k) ∧
    ∀ k ∈ R, ∀ j ∉ R, j ≠ i → crossing g i j < crossing g i k
  have hup : ∀ i R, P i R → ((∃ k, IsFirstCrossing (crossing f) i R k ∧ i < k) ↔
      ∃ k, IsFirstCrossing (crossing g) i R k ∧ i < k) := by
    rintro i R ⟨h1, h2, h3⟩
    rw [exists_isFirstCrossing_iff h1 h2, exists_isFirstCrossing_iff h1 h3]
    have h4 : #{l | l ≠ i ∧ l ∉ R} < n := by
      refine (card_lt_card ((ssubset_iff_of_subset (subset_univ _)).2
        ⟨i, mem_univ i, by simp⟩)).trans_eq (card_fin n)
    have h5 := congrFun (congrFun h i) ⟨_, h4⟩
    rwa [Bool.eq_iff_iff, encodingMatrix_eq_true_iff, encodingMatrix_eq_true_iff] at h5
  intro i j k hj hk
  refine hf.isCrossingPattern.le_iff_le_of_firstCrossings (crossing_comm f) hg.isCrossingPattern
    (crossing_comm g) P (fun i => ⟨by simp, by simp, by simp⟩) hup ?_ ?_ hj hk
  · intro i R hP
    rcases R.eq_empty_or_nonempty with rfl | hR
    · simp [IsFirstCrossing]
    · rw [exists_isFirstCrossing_lt_iff hf hfs hP.1 hR,
        exists_isFirstCrossing_lt_iff hg hgs hP.1 hR, hup i R hP]
  · rintro i R R' ⟨h1, h2, h3⟩ - h4 h5
    have key : ∀ X : Fin n → Fin n → ℝ, (∀ k, k ∈ R' ↔ k ∈ R ∧ ¬IsFirstCrossing X i R k) →
        (∀ k ∈ R, ∀ j ∉ R, j ≠ i → X i j < X i k) →
        ∀ k ∈ R', ∀ j ∉ R', j ≠ i → X i j < X i k := by
      intro X hR' hX k hk j hj hji
      obtain ⟨h6, h7⟩ := (hR' k).1 hk
      by_cases h8 : j ∈ R
      · have h9 : IsFirstCrossing X i R j := by_contra fun h9 => hj ((hR' j).2 ⟨h8, h9⟩)
        exact (h9.2 k h6).lt_of_ne fun h10 => h7 ⟨h6, fun l hl => h10 ▸ h9.2 l hl⟩
      · exact hX k h6 j h8 hji
    exact ⟨fun k hk => h1 k ((h5 k).1 hk).1, key _ h5 h2,
      key _ (fun k => (h5 k).trans (and_congr_right fun _ => not_congr (h4 k))) h3⟩

/-- Row `i` of the matrix of a simple arrangement has `n - 1 - i` ones, and they are in the first
`n - 1` columns. -/
theorem card_encodingMatrix_row (hf : IsPseudolineArrangement f) (hs : IsSimple f) (i : Fin n) :
    #{j | encodingMatrix f i j = true} = n - 1 - i ∧
      ∀ j, encodingMatrix f i j = true → (j : ℕ) < n - 1 := by
  constructor
  · have h1 : #(Ioi i) = n - 1 - i := Fin.card_Ioi i
    rw [← h1]
    refine (card_bij (fun k (hk : k ∈ Ioi i) => (⟨_, (card_crossing_lt f
      (mem_Ioi.1 hk).ne').trans_le (Nat.sub_le _ _)⟩ : Fin n)) ?_ ?_ ?_).symm
    · intro k hk
      exact mem_filter.2 ⟨mem_univ _, encodingMatrix_eq_true_iff.2 ⟨k, mem_Ioi.1 hk, rfl⟩⟩
    · intro k hk l hl h
      by_contra hkl
      have h2 : ∀ k l, i < k → i < l → crossing f i k < crossing f i l →
          #{m | m ≠ i ∧ crossing f i m < crossing f i k} ≠
            #{m | m ≠ i ∧ crossing f i m < crossing f i l} := fun k l hk hl h =>
        (card_lt_card ((ssubset_iff_of_subset (monotone_filter_right _
          fun m _ hm => ⟨hm.1, hm.2.trans h⟩)).2 ⟨k, by simp [hk.ne', h], by simp⟩)).ne
      have h3 := congrArg Fin.val h
      rcases (hs.crossing_ne hf (mem_Ioi.1 hk).ne (mem_Ioi.1 hl).ne hkl).lt_or_gt with h4 | h4
      · exact h2 k l (mem_Ioi.1 hk) (mem_Ioi.1 hl) h4 h3
      · exact h2 l k (mem_Ioi.1 hl) (mem_Ioi.1 hk) h4 h3.symm
    · intro j hj
      obtain ⟨k, hk, h⟩ := encodingMatrix_eq_true_iff.1 (mem_filter.1 hj).2
      exact ⟨k, mem_Ioi.2 hk, Fin.ext h⟩
  · intro j hj
    obtain ⟨k, hk, h⟩ := encodingMatrix_eq_true_iff.1 hj
    exact h ▸ card_crossing_lt f hk.ne'

end TopComb.Pseudolines
