module

public import TopComb.AlgebraicHelly.ShatterHellyMain
public import TopComb.AlgebraicHelly.ShatterReducedBetti

/-! # Polynomial homological-shatter fractional Helly

The low-order theorem implies the polynomial homological-shatter
conjecture directly. The bound below uses only the values for intersection
size at most d and ordinary/reduced singular homology in the relevant
degrees. -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicTopology Module

namespace TopComb.AlgebraicHelly

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype ι] [LinearOrder ι]

/-- Uniform bounded low-order *reduced* mod-two Betti numbers suffice.
For a uniform reduced bound B, the ordinary bound is B+1. -/
theorem shatter_fractionalHelly_reducedModTwo (A : ι → Set E) (d B : ℕ)
    (hd : Module.finrank ℝ E = d) (hd0 : 0 < d)
    (α : ℝ) (hα : 0 ≤ α) (hn : 2*(d+1) ≤ Fintype.card ι)
    (hfaces : α * ((Fintype.card ι).choose (d+1) : ℝ) ≤ (intersectingFaces A d).card)
    (hBfinite : ∀ S : Finset ι, S ≠ ∅ → ∀ q, S.card+q ≤ d →
      Module.Finite (ZMod 2) (reducedIntersectionHomology A S q))
    (hB : ∀ S : Finset ι, S ≠ ∅ → ∀ q, S.card+q ≤ d →
      Module.finrank (ZMod 2) (reducedIntersectionHomology A S q) ≤ B) :
    ∃ S : Finset ι, (familyIntersection (TopCat.of E) A S).Nonempty ∧
      α * (Fintype.card ι) ≤ ((B+1:ℕ):ℝ) * d * 2^(d+1) * (d+1).factorial * S.card := by
  apply shatter_fractionalHelly_modTwo A d (B+1) hd hd0 (by omega) α hα hn hfaces
  · intro S hs q hq
    have := hBfinite S hs q hq
    exact finite_intersectionHomology_of_reduced A S q
  · intro S hs q hq
    have := hBfinite S hs 0 (by omega)
    exact (finrank_intersectionHomology_le_reduced_add_one A S q).trans (by
      simpa only [Nat.add_le_add_iff_right] using hB S hs q hq)

/-- A polynomial bound on the relevant reduced Betti numbers gives
the explicit fractional Helly constant depending only on d, α and C.
This specializes to polynomial homological-shatter growth O(k^d). -/
theorem shatter_fractionalHelly_polynomial (A : ι → Set E) (d C : ℕ)
    (hd : Module.finrank ℝ E = d) (hd0 : 0 < d)
    (α : ℝ) (hα : 0 ≤ α) (hn : 2*(d+1) ≤ Fintype.card ι)
    (hfaces : α * ((Fintype.card ι).choose (d+1) : ℝ) ≤ (intersectingFaces A d).card)
    (hfinite : ∀ S : Finset ι, S ≠ ∅ → ∀ q, S.card+q ≤ d →
      Module.Finite (ZMod 2) (reducedIntersectionHomology A S q))
    (hpoly : ∀ S : Finset ι, S ≠ ∅ → ∀ q, S.card+q ≤ d →
      Module.finrank (ZMod 2) (reducedIntersectionHomology A S q) ≤ C*S.card^d) :
    ∃ S : Finset ι, (familyIntersection (TopCat.of E) A S).Nonempty ∧
      α * (Fintype.card ι) ≤ ((C*d^d+1:ℕ):ℝ) * d * 2^(d+1) * (d+1).factorial * S.card := by
  apply shatter_fractionalHelly_reducedModTwo A d (C*d^d) hd hd0 α hα hn hfaces hfinite
  intro S hs q hq
  exact (hpoly S hs q hq).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d))

end TopComb.AlgebraicHelly
