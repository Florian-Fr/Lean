module

public import MetricReconstruction.RotationQuotientDualityBockstein
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

public section

/-!
# Finite-coefficient homology in codimension one

The coefficient object `ZMod p` in integral modules computes the same singular
homology as the usual chains over `ZMod p`, with scalars restricted to the integers.
This gives the finite-field form of the Bockstein criterion for codimension-two
integral vanishing. The factorial annihilator also proves codimension-one
vanishing over `ZMod p` whenever `p` is prime to the factorial.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits TauCeti TopComb

namespace MetricReconstruction

open RegularFrame

/-- Vanishing with `ZMod p` coefficients is independent of whether the homology
is formed in integral modules or in `ZMod p`-modules. -/
theorem isZero_singularHomology_zmod_iff (X : TopCat.{0}) (j p : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj (ModuleCat.of ℤ (ZMod p))).obj X) ↔
      IsZero (((singularChains (ZMod p)).obj X).homology j) := by
  let F := ModuleCat.restrictScalars.{0} (algebraMap ℤ (ZMod p))
  let R := ModuleCat.of (ZMod p) (ZMod p)
  let e := ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ZMod p) (ZMod p)
  exact (Iso.isZero_iff (((singularHomologyFunctor _ j).mapIso e.symm).app X)).trans
    (F.isZero_singularHomologyFunctor_iff R j X)

/-- Integral vanishing in codimension two is equivalent to codimension-one
vanishing over each prime field of characteristic at most `n + 2`. -/
theorem isZero_rotationQuotientCodimensionTwoHomology_iff_forall_prime_field (n : ℕ)
    (hn : 3 ≤ n) :
    IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
      ((n + 1).choose 2 - 2)) ↔
    ∀ p : ℕ, p.Prime → p ≤ n + 2 →
      IsZero (((singularChains (ZMod p)).obj (TopCat.of (SimplexRotationQuotient n))).homology
        ((n + 1).choose 2 - 1)) := by
  rw [isZero_rotationQuotientCodimensionTwoHomology_iff_forall_prime n hn]
  congr! 3
  exact isZero_singularHomology_zmod_iff _ _ _

/-- Codimension-one homology over `ZMod p` vanishes when `p` is prime to the
order of the binary simplex rotation group. -/
theorem isZero_rotationQuotientCodimensionOneZModHomology_of_coprime (n : ℕ) (hn : 3 ≤ n)
    (p : ℕ) (hp : p.Coprime (n + 2).factorial) :
    IsZero (((singularChains (ZMod p)).obj (TopCat.of (SimplexRotationQuotient n))).homology
      ((n + 1).choose 2 - 1)) := by
  by_cases hzero : p = 0
  · subst p
    simp at hp
  apply (isZero_singularHomology_zmod_iff _ _ _).mp
  apply ModuleCat.isZero_iff_subsingleton.mpr
  let H := ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
    ((n + 1).choose 2 - 2)
  let e := rotationQuotientCodimensionOneZModLinearEquivKerNsmul n (by omega) p hzero
  have hkill (x : LinearMap.ker (p • (LinearMap.id : H →ₗ[ℤ] H))) : (x : H) = 0 := by
    have hp0 : p • (x : H) = 0 := x.property
    have hfac0 : (n + 2).factorial • (x : H) = 0 := ConcreteCategory.congr_hom
      (factorial_nsmul_id_rotationQuotientCodimensionTwoHomology_eq_zero n hn) x
    have hbezout := Nat.gcd_eq_gcd_ab p (n + 2).factorial
    rw [hp.gcd_eq_one, Nat.cast_one] at hbezout
    calc
      (x : H) = (1 : ℤ) • (x : H) := by simp
      _ = (Nat.gcdA p (n + 2).factorial * (p : ℤ) +
          Nat.gcdB p (n + 2).factorial * ((n + 2).factorial : ℤ)) • (x : H) := by
        rw [hbezout, mul_comm (Nat.gcdA _ _), mul_comm (Nat.gcdB _ _)]
      _ = 0 := by rw [add_zsmul, mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul,
        hp0, hfac0, zsmul_zero, zsmul_zero, add_zero]
  let : Subsingleton (LinearMap.ker (p • (LinearMap.id : H →ₗ[ℤ] H))) :=
    ⟨fun x y => Subtype.ext ((hkill x).trans (hkill y).symm)⟩
  exact e.injective.subsingleton

/-- Every characteristic larger than `n + 2` gives zero codimension-one homology. -/
theorem isZero_rotationQuotientCodimensionOnePrimeFieldHomology_of_lt (n : ℕ) (hn : 3 ≤ n)
    (p : ℕ) (hp : p.Prime) (hlt : n + 2 < p) :
    IsZero (((singularChains (ZMod p)).obj (TopCat.of (SimplexRotationQuotient n))).homology
      ((n + 1).choose 2 - 1)) :=
  isZero_rotationQuotientCodimensionOneZModHomology_of_coprime n hn p
    (hp.coprime_factorial_of_lt hlt)

end MetricReconstruction
