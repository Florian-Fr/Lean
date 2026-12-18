module

public import MetricReconstruction.RotationQuotientFirstHomology
public import MetricReconstruction.RotationQuotientSecondHomology
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

public section

/-!
# Low-degree integral cohomology of the simplex rotation quotient

The Kronecker map identifies cohomology in degrees one and two with the
homomorphisms from homology into `ℤ`, since zeroth homology is free and
first homology is zero. Second homology is torsion, so both groups vanish.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits TauCeti

namespace MetricReconstruction

open RegularFrame

private abbrev Z := ModuleCat.of ℤ ℤ

/-- The first integral cohomology of the simplex rotation quotient vanishes for `n ≥ 3`. -/
theorem isZero_rotationQuotientFirstCohomology (n : ℕ) (hn : 3 ≤ n) :
    IsZero ((TopCat.of (SimplexRotationQuotient n)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1) := by
  let X := TopCat.of (SimplexRotationQuotient n)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have he := X.singularKronecker_bijective_of_projective_homology_lt (R := Z) Z 1
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      exact ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ _))
  exact ⟨fun a b => he.1 ((isZero_rotationQuotientFirstHomology n hn).eq_of_src _ _)⟩

/-- The second integral cohomology of the simplex rotation quotient vanishes for `n ≥ 3`. -/
theorem isZero_rotationQuotientSecondCohomology (n : ℕ) (hn : 3 ≤ n) :
    IsZero ((TopCat.of (SimplexRotationQuotient n)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2) := by
  let X := TopCat.of (SimplexRotationQuotient n)
  let H := ((singularChains ℤ).obj X).homology 2
  let d := (n + 2).factorial
  have hd : (d : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (n + 2))
  have hann : d • 𝟙 H = 0 := factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero n (by omega)
  have hh (f : H ⟶ Z) : f = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx : d • x = 0 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hann) x
    have hf : (d : ℤ) * f x = 0 := by
      have hz := congrArg f hx
      simpa only [map_nsmul, map_zero, nsmul_eq_mul] using hz
    exact (mul_eq_zero.mp hf).resolve_left hd
  have he := X.singularKronecker_bijective_of_projective_homology_lt (R := Z) Z 2
    (fun j hj => by
      interval_cases j
      · exact ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ _)
      · exact (isZero_rotationQuotientFirstHomology n hn).projective)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun a b => he.1 ?_⟩
  exact (hh _).trans (hh _).symm

end MetricReconstruction
