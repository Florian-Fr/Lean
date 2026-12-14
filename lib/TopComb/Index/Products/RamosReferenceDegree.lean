module

public import TopComb.Index.Products.RamosReferenceRegular
public import TopComb.Index.Products.RamosDegree.Basic

/-!
# The degree parity of the moment-curve reference map

The reference map is admissible: it is equivariant, continuous, and has no zeros on the
boundary of the product of upper hemispheres. Its zeros are regular and are counted by
`choiceCount`. Thus its Brouwer degree modulo two is the coefficient `ramosParity`, as
required for the identification of the invariant in arXiv:1902.00935, Section 2.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb.Products.RamosReference

variable {k N : ℕ}

/-- The moment-curve reference map satisfies all admissibility conditions. -/
theorem isAdmissible_referenceMap (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (a : Fin N → ℝ) (ha : Function.Injective a) (hN : N = ∑ i, n i) :
    IsAdmissible n χ (referenceMap n χ a) where
  continuous := continuous_referenceMap n χ a
  equivariant := referenceMap_flip n χ a
  boundary_ne x hx hz := by
    obtain ⟨hclosed, i, hi⟩ := hx
    have hpos := last_pos_of_reference_zero n χ a ha hN x ⟨hclosed, hz⟩ i
    rw [hi] at hpos
    exact lt_irrefl _ hpos

/-- All reference zeros in the closed upper hemispheres are in the open upper hemispheres. -/
theorem referenceZeros_eq_open_zeros (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (a : Fin N → ℝ) (ha : Function.Injective a) (hN : N = ∑ i, n i) :
    referenceZeros n χ a = {x ∈ Bset n | referenceMap n χ a x = 0} := by
  ext x
  constructor
  · intro hx
    exact ⟨fun i => last_pos_of_reference_zero n χ a ha hN x hx i, hx.2⟩
  · rintro ⟨hx, hz⟩
    exact ⟨fun i => (hx i).le, hz⟩

/-- The reference-map computation for arXiv:1902.00935, Section 2: its actual Brouwer
degree parity equals the coefficient of the character product. -/
theorem degParity_referenceMap_eq_ramosParity (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k)) (a : Fin N → ℝ) (ha : Function.Injective a)
    (hN : N = ∑ i, n i) (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n) :
    degParity n L (referenceMap n χ a) = ramosParity n χ := by
  have hfin : {x ∈ Bset n | referenceMap n χ a x = 0}.Finite := by
    rw [← referenceZeros_eq_open_zeros n χ a ha hN]
    exact finite_referenceZeros n χ a ha hN
  rw [degParity_eq_ncard_zeros n L (referenceMap n χ a) (continuous_referenceMap n χ a)
    hfin (isLocalHomeomorphOn_referenceMap_chartB n χ a ha hN L),
    ← referenceZeros_eq_open_zeros n χ a ha hN, ncard_referenceZeros n χ a ha hN,
    ramosParity_eq_choiceCount]

/-- Distinct positive parameters for the moment-curve reference construction. -/
def sampleParameter (N : ℕ) (j : Fin N) : ℝ := (j.val : ℝ) + 1

theorem sampleParameter_injective (N : ℕ) : Function.Injective (sampleParameter N) := by
  intro i j hij
  apply Fin.ext
  have h : (i.val : ℝ) = (j.val : ℝ) := add_right_cancel hij
  exact_mod_cast h

theorem sampleParameter_pos (N : ℕ) (j : Fin N) : 0 < sampleParameter N j := by
  unfold sampleParameter
  positivity

/-- An admissible reference map with the algebraically computed degree parity exists
in every dimension covered by the paper, including empty and zero-dimensional factors. -/
theorem exists_admissible_reference (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (hN : N = ∑ i, n i) (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n) :
    ∃ F : SphereProduct n → EuclideanSpace ℝ (Fin N),
      IsAdmissible n χ F ∧ degParity n L F = ramosParity n χ :=
  ⟨referenceMap n χ (sampleParameter N),
    isAdmissible_referenceMap n χ _ (sampleParameter_injective N) hN,
    degParity_referenceMap_eq_ramosParity n χ _ (sampleParameter_injective N) hN L⟩

end TopComb.Products.RamosReference
