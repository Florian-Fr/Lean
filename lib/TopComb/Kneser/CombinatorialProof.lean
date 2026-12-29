module

public import TopComb.Kneser.SignedPairLabels
public import TopComb.Kneser.SignedSequences
public import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# A combinatorial proof of Kneser's conjecture

This is Section 3 of J. Matoušek, *A combinatorial proof of Kneser's conjecture*, Combinatorica 24
(2004), 163–170. The proof uses no topology and no triangulations.

Let `1 ≤ k` and `2k ≤ n`, and let `c` be a coloring of the `k`-element subsets of an `n`-element set
with the `n - 2k + 1` colors `2k, …, n`. A signed sequence `(s₁, …, sₘ)` gives the pairs `(Aᵢ, Bᵢ)`
of disjoint sets, where `Aᵢ` consists of the positive numbers among `s₁, …, sᵢ`, and `Bᵢ` of the
absolute values of the negative ones. The labels `TopComb.pairLabel` of these pairs form the label
sequence.

* By the parity argument `TopComb.SignedSequence.exists_opposite_labels` there is a signed sequence
  whose label sequence contains two opposite labels.
* Two opposite labels in a label sequence give two disjoint `k`-element sets of the same color
  (`TopComb.exists_disjoint_eq_of_pairLabel_eq_neg`).

## Main results

* `TopComb.exists_disjoint_eq_of_signedSequence`: two disjoint `k`-element sets have the same color.
* `TopComb.not_colorable_kneserGraph_of_signedSequence`,
  `TopComb.le_chromaticNumber_kneserGraph_of_signedSequence`: the Kneser graph `KG(n, k)` has no
  proper coloring with `n - 2k + 1` colors, so its chromatic number is at least `n - 2k + 2`.
-/

@[expose] public section

open Finset

namespace TopComb

variable {n k : ℕ}

/-- The set `A = {j | j ∈ S}` of a signed set `S ⊆ {±1, …, ±n}`. The number `j + 1` stands for the
element `j` of `Fin n`. -/
def positivePart (n : ℕ) (S : Finset ℤ) : Finset (Fin n) := {j | ((j : ℕ) + 1 : ℤ) ∈ S}

/-- The set `B = {j | -j ∈ S}` of a signed set `S ⊆ {±1, …, ±n}`. The number `j + 1` stands for the
element `j` of `Fin n`. -/
def negativePart (n : ℕ) (S : Finset ℤ) : Finset (Fin n) := {j | -((j : ℕ) + 1 : ℤ) ∈ S}

theorem positivePart_mono {S T : Finset ℤ} (h : S ⊆ T) : positivePart n S ⊆ positivePart n T :=
  fun _ hj ↦ mem_filter.2 ⟨mem_univ _, h (mem_filter.1 hj).2⟩

theorem negativePart_mono {S T : Finset ℤ} (h : S ⊆ T) : negativePart n S ⊆ negativePart n T :=
  fun _ hj ↦ mem_filter.2 ⟨mem_univ _, h (mem_filter.1 hj).2⟩

theorem disjoint_positivePart_negativePart {S : Finset ℤ} (hS : SignedSequence.IsSignedSet n S) :
    Disjoint (positivePart n S) (negativePart n S) :=
  disjoint_left.2 fun _ hj hj' ↦ (hS _ (mem_filter.1 hj).2).2.2 (mem_filter.1 hj').2

theorem positivePart_neg (S : Finset ℤ) : positivePart n (S.image Neg.neg) = negativePart n S := by
  ext j
  simp only [positivePart, negativePart, mem_filter, mem_univ, true_and, mem_image,
    neg_eq_iff_eq_neg, exists_eq_right]

theorem negativePart_neg (S : Finset ℤ) : negativePart n (S.image Neg.neg) = positivePart n S := by
  ext j
  simp only [positivePart, negativePart, mem_filter, mem_univ, true_and, mem_image, neg_inj,
    exists_eq_right]

/-- A nonempty signed set gives a pair of sets that are not both empty. -/
theorem nonempty_positivePart_union {S : Finset ℤ} (hS : SignedSequence.IsSignedSet n S)
    (h : S.Nonempty) : (positivePart n S ∪ negativePart n S).Nonempty := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨h0, hn, -⟩ := hS x hx
  rw [abs_le] at hn
  rcases h0.lt_or_gt with h | h
  · refine ⟨⟨(-x).toNat - 1, by omega⟩, mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_⟩)⟩
    convert hx
    simp only
    omega
  · refine ⟨⟨x.toNat - 1, by omega⟩, mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)⟩
    convert hx
    simp only
    omega

/-- The labels of the pairs of disjoint sets, as labels of signed sets, satisfy the conditions of
the parity argument. -/
theorem isLabelling_pairLabel (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    {c : {S : Finset (Fin n) // #S = k} → ℕ} (hc : ∀ S, 2 * k ≤ c S ∧ c S ≤ n) :
    SignedSequence.IsLabelling n fun S ↦ pairLabel c (positivePart n S) (negativePart n S) where
  empty := by simpa [positivePart, negativePart] using pairLabel_empty (c := c) hk
  range _ _ := pairLabel_range hn hc hk _ _
  neg S hS h := by
    simp only [positivePart_neg, negativePart_neg]
    exact pairLabel_swap (disjoint_positivePart_negativePart hS) (nonempty_positivePart_union hS h)

/-- **Kneser's conjecture** (L. Lovász), with the combinatorial proof in Section 3 of J. Matoušek,
*A combinatorial proof of Kneser's conjecture* (2004): if the `k`-element subsets of an `n`-element
set, `n ≥ 2k ≥ 2`, are colored with `n - 2k + 1` colors, then two disjoint ones have the same
color. -/
theorem exists_disjoint_eq_of_signedSequence (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (c : {S : Finset (Fin n) // #S = k} → Fin (n - 2 * k + 1)) :
    ∃ S T, Disjoint S.1 T.1 ∧ c S = c T := by
  -- the colors are renamed to `2k, …, n`
  let c' (S : {S : Finset (Fin n) // #S = k}) : ℕ := 2 * k + c S
  have hc (S) : 2 * k ≤ c' S ∧ c' S ≤ n := ⟨Nat.le_add_right _ _, by
    have := (c S).2
    change 2 * k + (c S : ℕ) ≤ n
    omega⟩
  obtain ⟨s, hs, i, -, j, -, hij, h⟩ :=
    SignedSequence.exists_opposite_labels (isLabelling_pairLabel hk hn hc)
  have hsub : (s.take i).toFinset ⊆ (s.take j).toFinset := fun x hx ↦
    List.mem_toFinset.2 ((List.take_subset_take_left s hij.le) (List.mem_toFinset.1 hx))
  obtain ⟨S, T, hST, h⟩ := exists_disjoint_eq_of_pairLabel_eq_neg hk (fun S ↦ (hc S).1)
    (positivePart_mono hsub) (negativePart_mono hsub)
    (disjoint_positivePart_negativePart (SignedSequence.isSignedSet_take hs j)) h
  exact ⟨S, T, hST, Fin.ext (Nat.add_left_cancel h)⟩

/-- **Kneser's conjecture**, with the combinatorial proof in Section 3 of J. Matoušek, *A
combinatorial proof of Kneser's conjecture* (2004): for `n ≥ 2k ≥ 2` the Kneser graph `KG(n, k)` has
no proper coloring with `n - 2k + 1` colors. -/
theorem not_colorable_kneserGraph_of_signedSequence (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ¬ (SimpleGraph.kneserGraph (Fin n) k).Colorable (n - 2 * k + 1) := fun ⟨C⟩ ↦ by
  obtain ⟨S, T, hST, h⟩ := exists_disjoint_eq_of_signedSequence hk hn C
  exact C.valid ((SimpleGraph.kneserGraph_adj_iff_disjoint hk S T).2 hST) h

/-- **Kneser's conjecture for the chromatic number**, with the combinatorial proof in Section 3 of
J. Matoušek, *A combinatorial proof of Kneser's conjecture* (2004): `χ(KG(n, k)) ≥ n - 2k + 2` for
`n ≥ 2k ≥ 2`. -/
theorem le_chromaticNumber_kneserGraph_of_signedSequence (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ((n - 2 * k + 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.kneserGraph (Fin n) k).chromaticNumber := by
  by_contra h
  exact not_colorable_kneserGraph_of_signedSequence hk hn
    (SimpleGraph.chromaticNumber_le_iff_colorable.1
      (Order.le_of_lt_add_one (by exact_mod_cast not_le.1 h)))

end TopComb
