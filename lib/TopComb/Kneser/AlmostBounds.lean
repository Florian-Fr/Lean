module

public import TopComb.Kneser.AlmostDefect
public import TopComb.Kneser.UniformDefect
public import TopComb.Kneser.Product
public import TopComb.Kneser.Transversal

/-!
# Chromatic numbers of uniform and almost stable families

The Alon–Frankl–Lovász equality for every `r ≥ 2` and the transversal almost stable equality
for prime `r`: Theorems 2.2 and 3.10 of arXiv:1710.09434. The almost stable graph bound is
Theorem 4.3 of that paper.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

/-- Theorem 2.2 of arXiv:1710.09434: the Alon–Frankl–Lovász chromatic number for every `r ≥ 2`. -/
theorem familyChromatic_kSets {r n k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * k ≤ n) :
    familyChromatic r (kSets n k) = (n - r * (k - 1) + r - 2) / (r - 1) := by
  have hF : ∅ ∉ kSets n k := by simp only [mem_kSets, card_empty]; omega
  refine familyChromatic_eq_of_subset_kSets hr hk hn subset_rfl fun c hc => ?_
  exact not_familyColorable_of_colorabilityDefect hr hF
    (by rwa [colorabilityDefect_kSets r n hk])

/-- Theorem 3.10 of arXiv:1710.09434: the transversal almost stable `k`-sets have the
Kneser chromatic number for a prime `r` when every partition class has at most `r - 1` vertices. -/
theorem familyChromatic_almost_transversal_kSets {r n k : ℕ} (hr : r.Prime)
    (hk : 1 ≤ k) (hn : r * k ≤ n) {ι : Type*} [DecidableEq ι]
    (col : Fin n → ι) (hcol : ∀ a, (univ.filter fun v => col v = a).card ≤ r - 1) :
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsAlmostStable σ ∧ IsTransversal col σ} =
      (n - r * (k - 1) + r - 2) / (r - 1) := by
  have hF : ∅ ∉ kSets n k := by simp only [mem_kSets, card_empty]; omega
  refine familyChromatic_eq_of_subset_kSets hr.two_le hk hn (fun _ h => h.1) ?_
  intro c hc hcolor
  have hw := tcdWitness_almost_colorabilityDefect hr.two_le hF
  rw [colorabilityDefect_kSets r n hk] at hw
  apply not_familyColorable_transversal_of_tcdWitness hr col hcol hw hc
  exact hcolor.mono fun σ hσ => ⟨hσ.1.1, hσ.1.2, hσ.2⟩

/-- Theorem 4.3 of arXiv:1710.09434: the ordinary `2`-colorability defect bounds the chromatic
number of the almost stable subfamily. -/
theorem not_familyColorable_two_almost {n c : ℕ} {F : Set (Finset (Fin n))}
    (hF : ∅ ∉ F) (hc : c < colorabilityDefect 2 F) :
    ¬ FamilyColorable 2 c {σ | σ ∈ F ∧ IsAlmostStable σ} :=
  not_familyColorable_almost_of_colorabilityDefect_primePow Nat.prime_two.isPrimePow hF
    (by simpa using hc)

/-- The chromatic-number form of Theorem 4.3 of arXiv:1710.09434. -/
theorem colorabilityDefect_two_le_familyChromatic_almost {n : ℕ}
    {F : Set (Finset (Fin n))} (hF : ∅ ∉ F) :
    colorabilityDefect 2 F ≤ familyChromatic 2 {σ | σ ∈ F ∧ IsAlmostStable σ} := by
  by_contra h
  exact not_familyColorable_two_almost hF (Nat.lt_of_not_ge h)
    (familyColorable_familyChromatic (by omega) (fun h => hF h.1))

end TopComb
