import TopComb.Kneser.StableBounds
import TopComb.Kneser.ThreeStable
import StableKneser.Alternating

/-!
# Stable Kneser chromatic numbers and colorability defects

Theorems 3.6, 3.8 and 3.10, Corollary 3.11, Theorems 4.1–4.3, 4.6–4.7 and 4.9, Corollary 4.10
and Lemma 4.5 of arXiv:1710.09434. Topological-defect inequalities are stated for every witness.
-/

noncomputable section

open TopComb Finset

namespace StableKneser

/-- Theorem 3.6 of arXiv:1710.09434: the chromatic number of the `2`-stable Kneser hypergraph. -/
theorem theorem_3_6 {r n k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * k ≤ n) :
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsStable 2 σ} =
      (n - r * (k - 1) + r - 2) / (r - 1) :=
  familyChromatic_two_stable_kSets hr hk hn

/-- Theorem 3.8 of arXiv:1710.09434: the chromatic number of the `3`-stable Kneser hypergraph
for `r ≥ 4`, `r ∉ {6, 12}`, with `n` even or `k ≢ 2 (mod 3)` when `r = 4`. -/
theorem theorem_3_8 {r n k : ℕ} (hr : 4 ≤ r) (h6 : r ≠ 6) (h12 : r ≠ 12) (hk : 1 ≤ k)
    (hn : r * k ≤ n) (h4 : r = 4 → Even n ∨ k % 3 ≠ 2) :
    familyChromatic r {σ ∈ kSets n k | IsStable 3 σ} = (n - r * (k - 1) + r - 2) / (r - 1) :=
  familyChromatic_threeStable_kSets hr h6 h12 hk hn fun h =>
    (h4 h).imp Nat.even_iff.1 id

/-- Theorem 3.10 of arXiv:1710.09434: almost stable transversals for prime `r`. -/
theorem theorem_3_10 {r n k : ℕ} (hr : r.Prime) (hk : 1 ≤ k) (hn : r * k ≤ n)
    {ι : Type*} [DecidableEq ι] (col : Fin n → ι)
    (hcol : ∀ a, (univ.filter fun v => col v = a).card ≤ r - 1) :
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsAlmostStable σ ∧ IsTransversal col σ} =
      (n - r * (k - 1) + r - 2) / (r - 1) :=
  familyChromatic_almost_transversal_kSets hr hk hn col hcol

/-- Corollary 3.11 of arXiv:1710.09434: alternating unions of two `r`-stable sets. -/
theorem corollary_3_11 {n r ℓ : ℕ} (hr : r.Prime) (hℓ : 1 ≤ ℓ)
    (hn : r * (2 * ℓ) ≤ n) (hdiv : (r - 1) ∣ n) :
    familyChromatic r {σ | σ ∈ kSets n (2 * ℓ) ∧ IsAlmostStable σ ∧
      IsAlternatingStableUnion r ℓ σ} = (n - r * (2 * ℓ - 1) + r - 2) / (r - 1) :=
  familyChromatic_alternating_stable_kSets hr hℓ hn hdiv

/-- Theorem 4.1 of arXiv:1710.09434 (Kříž), in colorability form. -/
theorem theorem_4_1 {r n c : ℕ} (hr : 2 ≤ r) {F : Set (Finset (Fin n))}
    (hF : ∅ ∉ F) (hc : (r - 1) * c < colorabilityDefect r F) :
    ¬ FamilyColorable r c F :=
  not_familyColorable_of_colorabilityDefect hr hF hc

/-- The chromatic-number form of Theorem 4.1 of arXiv:1710.09434. -/
theorem theorem_4_1_chromatic {r n : ℕ} (hr : 2 ≤ r)
    {F : Set (Finset (Fin n))} (hF : ∅ ∉ F) :
    colorabilityDefect r F ≤ (r - 1) * familyChromatic r F :=
  colorabilityDefect_le_familyChromatic hr hF

/-- Theorem 4.2 of arXiv:1710.09434, in colorability form. -/
theorem theorem_4_2 {r n c : ℕ} (hr : 3 ≤ r) {F : Set (Finset (Fin n))}
    (hF : ∅ ∉ F) (hc : (r - 1) * c < colorabilityDefect r F) :
    ¬ FamilyColorable r c {σ | σ ∈ F ∧ IsStable 2 σ} :=
  not_familyColorable_stable_of_colorabilityDefect hr hF hc

/-- The chromatic-number form of Theorem 4.2 of arXiv:1710.09434. -/
theorem theorem_4_2_chromatic {r n : ℕ} (hr : 3 ≤ r)
    {F : Set (Finset (Fin n))} (hF : ∅ ∉ F) :
    colorabilityDefect r F ≤ (r - 1) * familyChromatic r {σ | σ ∈ F ∧ IsStable 2 σ} :=
  colorabilityDefect_le_familyChromatic_stable hr hF

/-- Theorem 4.3 of arXiv:1710.09434, in colorability form. -/
theorem theorem_4_3 {n c : ℕ} {F : Set (Finset (Fin n))}
    (hF : ∅ ∉ F) (hc : c < colorabilityDefect 2 F) :
    ¬ FamilyColorable 2 c {σ | σ ∈ F ∧ IsAlmostStable σ} :=
  not_familyColorable_two_almost hF hc

/-- The chromatic-number form of Theorem 4.3 of arXiv:1710.09434. -/
theorem theorem_4_3_chromatic {n : ℕ} {F : Set (Finset (Fin n))} (hF : ∅ ∉ F) :
    colorabilityDefect 2 F ≤ familyChromatic 2 {σ | σ ∈ F ∧ IsAlmostStable σ} :=
  colorabilityDefect_two_le_familyChromatic_almost hF

/-- Lemma 4.5 of arXiv:1710.09434: the ordinary defect has a topological-defect witness. -/
theorem lemma_4_5 {r n : ℕ} (hr : 2 ≤ r) {F : Set (Finset (Fin n))} (hF : ∅ ∉ F) :
    TcdWitness r F (colorabilityDefect r F) :=
  tcdWitness_colorabilityDefect hr hF

/-- Theorem 4.6 of arXiv:1710.09434, for every topological-defect witness. -/
theorem theorem_4_6 {r n w c : ℕ} (hpp : IsPrimePow r)
    {F : Set (Finset (Fin n))} (hw : TcdWitness r F w) (hc : (r - 1) * c < w) :
    ¬ FamilyColorable r c F :=
  not_familyColorable_of_tcdWitness hpp hw hc

/-- The chromatic-number form of Theorem 4.6 of arXiv:1710.09434. -/
theorem theorem_4_6_chromatic {r n w : ℕ} (hpp : IsPrimePow r)
    {F : Set (Finset (Fin n))} (hF : ∅ ∉ F) (hw : TcdWitness r F w) :
    w ≤ (r - 1) * familyChromatic r F := by
  by_contra h
  exact theorem_4_6 hpp hw (Nat.lt_of_not_ge h)
    (familyColorable_familyChromatic hpp.two_le hF)

/-- Theorem 4.7 of arXiv:1710.09434, for every topological-defect witness. -/
theorem theorem_4_7 {r n w c : ℕ} (hr : r.Prime) {ι : Type*} [DecidableEq ι]
    (col : Fin n → ι) (hcol : ∀ a, (univ.filter fun v => col v = a).card ≤ r - 1)
    {F : Set (Finset (Fin n))} (hw : TcdWitness r F w) (hc : (r - 1) * c < w) :
    ¬ FamilyColorable r c {σ | σ ∈ F ∧ IsTransversal col σ} :=
  not_familyColorable_transversal_of_tcdWitness hr col hcol hw hc

/-- The chromatic-number form of Theorem 4.7 of arXiv:1710.09434. -/
theorem theorem_4_7_chromatic {r n w : ℕ} (hr : r.Prime) {ι : Type*} [DecidableEq ι]
    (col : Fin n → ι) (hcol : ∀ a, (univ.filter fun v => col v = a).card ≤ r - 1)
    {F : Set (Finset (Fin n))} (hF : ∅ ∉ F) (hw : TcdWitness r F w) :
    w ≤ (r - 1) * familyChromatic r {σ | σ ∈ F ∧ IsTransversal col σ} := by
  by_contra h
  exact theorem_4_7 hr col hcol hw (Nat.lt_of_not_ge h)
    (familyColorable_familyChromatic hr.two_le (fun h => hF h.1))

/-- Theorem 4.9 of arXiv:1710.09434, for every topological-defect witness: for `s ≥ 2` and a
prime power `r > 6s - 6`, the `s`-stable members of `F` have no proper coloring with `c` colors
when `(r - 1) c < w`. -/
theorem theorem_4_9 {r n w c s : ℕ} (hs : 2 ≤ s) (hpp : IsPrimePow r) (hr : 6 * s - 6 < r)
    {F : Set (Finset (Fin n))} (h : TcdWitness r F w) (hc : (r - 1) * c < w) :
    ¬ FamilyColorable r c {σ | σ ∈ F ∧ IsStable s σ} :=
  not_familyColorable_stable_of_tcdWitness hs hpp hr h hc

/-- Corollary 4.10 of arXiv:1710.09434: the chromatic number of the `s`-stable Kneser hypergraph
for `s ≥ 2` and a prime power `r > 6s - 6`. -/
theorem corollary_4_10 {r n k s : ℕ} (hs : 2 ≤ s) (hpp : IsPrimePow r) (hr : 6 * s - 6 < r)
    (hk : 1 ≤ k) (hn : r * k ≤ n) :
    familyChromatic r {σ ∈ kSets n k | IsStable s σ} = (n - r * (k - 1) + r - 2) / (r - 1) :=
  familyChromatic_stable_kSets hs hpp hr hk hn

end StableKneser
