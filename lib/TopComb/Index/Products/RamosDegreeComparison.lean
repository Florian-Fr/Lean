module

public import TopComb.Index.Products.RamosDegree.Invariant
public import TopComb.Index.Products.RamosReferenceDegree

@[expose] public section

/-!
# Degree parity and the Ramos coefficient

The degree parity of every admissible equivariant map is the coefficient of the top
monomial in the product of its character polynomials. Parity independence reduces the
claim to the moment-curve reference map, whose regular zeros are counted by allocations
of equations to sphere factors. This identifies the two definitions of the invariant
in Section 2 of arXiv:1902.00935.
-/

noncomputable section

namespace TopComb.Products

variable {k N : ℕ}

/-- The degree invariant of Section 2 of arXiv:1902.00935 equals the Ramos coefficient.
The assertion holds for every admissible map, with no hypothesis on its interior zeros. -/
theorem degParity_eq_ramosParity (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin N)) (hN : N = ∑ i, n i)
    (hF : IsAdmissible n χ F) : degParity n L F = ramosParity n χ := by
  obtain ⟨R, hR, hv⟩ := RamosReference.exists_admissible_reference n χ hN L
  exact (degParity_eq_of_admissible n χ L F R hN hF hR).trans hv

/-- An admissible map has the same zeros in the open and closed products of upper
hemispheres, since its boundary values are nonzero. -/
theorem zeros_closedBset_eq_Bset (n : Fin k → ℕ)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin N))
    (hne : ∀ x ∈ boundaryBset n, F x ≠ 0) :
    {x ∈ closedBset n | F x = 0} = {x ∈ Bset n | F x = 0} := by
  ext x
  constructor
  · rintro ⟨hx, hzero⟩
    refine ⟨fun i => lt_of_le_of_ne (hx i) ?_, hzero⟩
    intro he
    exact hne x ⟨hx, i, he.symm⟩ hzero
  · rintro ⟨hx, hzero⟩
    exact ⟨fun i => (hx i).le, hzero⟩

end TopComb.Products
