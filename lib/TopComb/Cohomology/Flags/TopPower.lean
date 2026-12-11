module

public import TopComb.Cohomology.Grassmann.VandermondeTruncation
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
public import TauCeti.RingTheory.MvPolynomial.Polarization
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-!
# A linear form with nonzero top power in the coinvariant ring

The rational coinvariant ring of the symmetric group contains a linear
form with nonzero power in degree `n*(n-1)/2`. Multiplication by the
Vandermonde detects the staircase monomial. Rational polarization then
gives a power of a single linear form in the same degree.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/FlagTopPower.lean`.
-/

noncomputable section
namespace TopComb.Geometry.FlagBorel
open Finset MvPolynomial TauCeti AlternantTest

/-- The rational Borel presentation of the full complex flag manifold. -/
def relations (n : ℕ) : Ideal (Roots n) :=
  Ideal.span (Set.range fun j => esymm (Fin n) ℚ (j+1))

abbrev Coinvariant (n : ℕ) := Roots n ⧸ relations n
abbrev proj (n : ℕ) := Ideal.Quotient.mk (relations n)

abbrev staircaseExponents (n : ℕ) := Finsupp.equivFunOnFinite.symm (Fin.val : Fin n → ℕ)

private theorem elementary_annihilates (n j : ℕ) : esymm (Fin n) ℚ (j+1) ∈ annihilator 0 n := by
  apply ((annihilator 0 n).unit_mul_mem_iff_mem ((isUnit_one.neg).pow (j+1))).mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have h := congrArg (testMap 0 n) (sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := Fin n) ℚ (j+1))
  rw [map_sum, sum_eq_single 0] at h
  · simpa only [hsymm_zero, one_mul, Nat.sub_zero, Nat.succ_ne_zero, ↓reduceIte, map_zero] using h
  · intro i hi hi0
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (high_complete (Nat.pos_of_ne_zero hi0)), zero_mul]
  · simp

/-- The monomial with exponents `0,1,…,n-1` survives the elementary symmetric relations. -/
theorem staircase_monomial_ne_zero (n : ℕ) : proj n (monomial (staircaseExponents n) 1) ≠ 0 := by
  intro hz
  have hrel : relations n ≤ annihilator 0 n := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact elementary_annihilates n j
  have h := Submodule.mem_colon_singleton.mp (hrel (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  let δ := Finsupp.equivFunOnFinite.symm (fun i : Fin n => n-1-i.val)
  have hcoeff : (monomial (staircaseExponents n) 1 * staircase n).coeff (staircaseExponents n + δ) = 1 := by
    rw [coeff_monomial_mul, one_mul]
    simpa [δ, staircase] using coeff_alternant_of_injective (R := ℚ) (injective_staircase n) (1 : Equiv.Perm (Fin n))
  obtain ⟨i, hi⟩ := mem_truncation.mp h _ (MvPolynomial.mem_support_iff.mpr (hcoeff ▸ one_ne_zero))
  change 0+n ≤ i.val+(n-1-i.val) at hi
  have := i.isLt
  omega

/-- A rational linear combination of the `n` variables has nonzero top power. -/
theorem exists_linear_top_power (n : ℕ) :
    ∃ c : Fin n → ℚ, (proj n (∑ i, c i • X i)) ^ (n*(n-1)/2) ≠ 0 := by
  classical
  let d := n*(n-1)/2
  have hdeg : (staircaseExponents n).degree = d := by
    rw [Finsupp.degree_eq_sum]
    exact (Fin.sum_univ_eq_sum_range (fun i => i) n).trans (sum_range_id n)
  have hspan := TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule
    (Set.univ : Set (Fin n → ℚ)) (fun _ hp => _root_.MvPolynomial.funext fun x => by simpa using hp x trivial) d
  by_contra! hall
  have hle : homogeneousSubmodule (Fin n) ℚ d ≤ (relations n).restrictScalars ℚ := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨c, _, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_pow (proj n) _ d).trans (hall c))
  exact staircase_monomial_ne_zero n (Ideal.Quotient.eq_zero_iff_mem.mpr
    (hle (isHomogeneous_monomial (1 : ℚ) hdeg)))

end TopComb.Geometry.FlagBorel
