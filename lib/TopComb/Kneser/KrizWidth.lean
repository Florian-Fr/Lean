module

public import TopComb.Kneser.Product

/-!
# Kříž's width

Kříž's `r`-width `ω(G, r)` of a family `G` of finite sets (I. Kříž, *Equivariant cohomology and
lower bounds for chromatic numbers*, Trans. Amer. Math. Soc. 333 (1992), as recalled in
Section 4 of arXiv:1607.01003) is the number of ground elements left uncovered by the largest
union of `r` sets, none of which contains a member of `G`. The `r` sets are not required to be
disjoint.

* `krizWidth_eq_colorabilityDefect`: the width equals the colorability defect
  `colorabilityDefect r G`, whose admissible sets are pairwise disjoint: overlapping sets are
  shrunk to disjoint ones with the same union, and subsets of a set containing no member of `G`
  contain no member of `G`.
* `krizWidth_le_familyChromatic`: Kříž's theorem `ω(G, r) ≤ (r - 1) χ([G, r])` for every
  `r ≥ 2` (Theorem 4.3 of arXiv:1607.01003), from `colorabilityDefect_le_familyChromatic`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {α : Type*} [Fintype α]

/-- The admissible tuples in Kříž's width: `r` sets, not necessarily disjoint, none of which
contains a member of `G`. -/
def KrizTuple (r : ℕ) (G : Set (Finset α)) (M : Fin r → Finset α) : Prop :=
  ∀ i, ∀ σ ∈ G, ¬ σ ⊆ M i

/-- The largest number of elements covered by an admissible tuple. -/
def maxKrizUnion (r : ℕ) (G : Set (Finset α)) : ℕ := by
  classical
  exact (univ.filter (KrizTuple r G)).sup (fun M => (univ.biUnion M).card)

/-- Kříž's `r`-width `ω(G, r)`: the least number of uncovered elements over all admissible
tuples (Section 4 of arXiv:1607.01003). -/
def krizWidth (r : ℕ) (G : Set (Finset α)) : ℕ :=
  Fintype.card α - maxKrizUnion r G

variable [DecidableEq α]

omit [Fintype α] in
/-- A tuple of sets has a disjoint shrinking with the same union: each set loses the elements
of the sets with smaller index. -/
theorem exists_disjoint_shrink {r : ℕ} (M : Fin r → Finset α) :
    ∃ D : Fin r → Finset α, (∀ i, D i ⊆ M i) ∧ (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      univ.biUnion D = univ.biUnion M := by
  refine ⟨fun i => M i \ (univ.filter (· < i)).biUnion M, fun i => sdiff_subset, ?_, ?_⟩
  · intro i j hij
    rw [disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (mem_sdiff.mp hxj).2 (mem_biUnion.mpr ⟨i, by simpa using h, (mem_sdiff.mp hxi).1⟩)
    · exact (mem_sdiff.mp hxi).2 (mem_biUnion.mpr ⟨j, by simpa using h, (mem_sdiff.mp hxj).1⟩)
  · ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_sdiff, mem_filter, not_exists, not_and]
    constructor
    · rintro ⟨i, hi, -⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      have hne : (univ.filter fun j => x ∈ M j).Nonempty := ⟨i, by simpa using hi⟩
      let j := (univ.filter fun j => x ∈ M j).min' hne
      have hj : x ∈ M j := by simpa using (univ.filter fun j => x ∈ M j).min'_mem hne
      refine ⟨j, hj, fun l hl hxl => ?_⟩
      have hle : j ≤ l := (univ.filter fun j => x ∈ M j).min'_le l (by simpa using hxl)
      exact absurd hl (not_lt.mpr hle)

/-- Kříž's maximal union equals the maximal total size of a disjoint admissible tuple. -/
theorem maxKrizUnion_eq (r : ℕ) (G : Set (Finset α)) :
    maxKrizUnion r G = maxAvoidingCardOn r univ G := by
  classical
  apply le_antisymm
  · unfold maxKrizUnion
    apply Finset.sup_le
    intro M hM
    have hM : KrizTuple r G M := (mem_filter.mp hM).2
    obtain ⟨D, hDM, hDd, hDU⟩ := exists_disjoint_shrink M
    have hD : AvoidingTupleOn r univ G D :=
      ⟨fun _ => subset_univ _, hDd, fun i σ hσ hsub => hM i σ hσ (hsub.trans (hDM i))⟩
    have hcard : (univ.biUnion M).card = ∑ i, (D i).card := by
      rw [← hDU, card_biUnion (fun i _ j _ hij => hDd i j hij)]
    calc _ = ∑ i, (D i).card := by convert hcard
      _ ≤ _ := hD.sum_card_le_max
  · unfold maxAvoidingCardOn
    apply Finset.sup_le
    intro A hA
    have hA : AvoidingTupleOn r univ G A := (mem_filter.mp hA).2
    have hK : KrizTuple r G A := hA.2.2
    rw [← card_biUnion (fun i _ j _ hij => hA.2.1 i j hij)]
    unfold maxKrizUnion
    convert Finset.le_sup (f := fun M : Fin r → Finset α => (univ.biUnion M).card)
      (mem_filter.mpr ⟨mem_univ A, hK⟩)

/-- Kříž's width is the colorability defect. -/
theorem krizWidth_eq_colorabilityDefect (r : ℕ) (G : Set (Finset α)) :
    krizWidth r G = colorabilityDefect r G := by
  simp only [krizWidth, colorabilityDefect, colorabilityDefectOn, maxKrizUnion_eq, card_univ]

/-- **Kříž's theorem** in colorability form (Theorem 4.3 of arXiv:1607.01003): a family of
nonempty sets on `Fin n` has no proper `c`-coloring of `[G, r]` when
`(r - 1) c < ω(G, r)`, for every `r ≥ 2`. -/
theorem not_familyColorable_of_krizWidth {n r c : ℕ} (hr : 2 ≤ r)
    {G : Set (Finset (Fin n))} (hG : ∅ ∉ G) (hc : (r - 1) * c < krizWidth r G) :
    ¬ FamilyColorable r c G :=
  not_familyColorable_of_colorabilityDefect hr hG (by rwa [← krizWidth_eq_colorabilityDefect])

/-- **Kříž's theorem** (Theorem 4.3 of arXiv:1607.01003): `ω(G, r) ≤ (r - 1) χ([G, r])` for
every `r ≥ 2` and every family of nonempty sets. -/
theorem krizWidth_le_familyChromatic {n r : ℕ} (hr : 2 ≤ r)
    {G : Set (Finset (Fin n))} (hG : ∅ ∉ G) :
    krizWidth r G ≤ (r - 1) * familyChromatic r G := by
  rw [krizWidth_eq_colorabilityDefect]
  exact colorabilityDefect_le_familyChromatic hr hG

end TopComb
