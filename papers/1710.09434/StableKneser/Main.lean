import TopComb.Kneser.StableBounds
import StableKneser.Alternating

/-!
# Stable Kneser chromatic numbers and colorability defects

Theorems 3.6 and 3.10, Corollary 3.11, Theorems 4.1–4.3 and 4.6–4.7, and Lemma 4.5
of arXiv:1710.09434. Topological-defect inequalities are stated for every witness.
-/

noncomputable section

open TopComb Finset

namespace StableKneser

/-- Theorem 3.6 of arXiv:1710.09434: the chromatic number of the `2`-stable Kneser hypergraph. -/
theorem theorem_3_6 {r n k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * k ≤ n) :
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsStable 2 σ} =
      (n - r * (k - 1) + r - 2) / (r - 1) :=
  familyChromatic_two_stable_kSets hr hk hn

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

end StableKneser
