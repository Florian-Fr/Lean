module

public import TopComb.AlgebraicHelly.ShatterOpenSupportVanishing
public import TauCeti.AlgebraicTopology.Singular.Reduced

/-! # Reduced Betti bounds imply the ordinary Betti input -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicTopology Module TauCeti

namespace TopComb.AlgebraicHelly

variable {E ι : Type} [NormedAddCommGroup E]
variable (A : ι → Set E)

/-- The reduced mod-two homology of degree `q` of the intersection of the members in `S`. -/
abbrev reducedIntersectionHomology (S : Finset ι) (q : ℕ) :=
  (reducedSingularHomologyFunctor (ModuleCat.of (ZMod 2) (ZMod 2)) q).obj
    (TopCat.of (familyIntersection (TopCat.of E) A S))

/-- Finiteness of reduced homology gives the needed ordinary
singular-homology finiteness. -/
theorem finite_intersectionHomology_of_reduced (S : Finset ι) (q : ℕ)
    [Module.Finite (ZMod 2) (reducedIntersectionHomology A S q)] :
    Module.Finite (ZMod 2) (intersectionHomology (TopCat.of E) (ZMod 2) A S q) :=
  ModuleCat.finite_singularHomology_of_finite_reducedSingularHomology _ q

/-- Ordinary Betti numbers are at most reduced Betti numbers plus one,
including empty intersections. -/
theorem finrank_intersectionHomology_le_reduced_add_one (S : Finset ι) (q : ℕ)
    [Module.Finite (ZMod 2) (reducedIntersectionHomology A S 0)] :
    Module.finrank (ZMod 2) (intersectionHomology (TopCat.of E) (ZMod 2) A S q) ≤
      Module.finrank (ZMod 2) (reducedIntersectionHomology A S q)+1 := by
  let X := TopCat.of (familyIntersection (TopCat.of E) A S)
  let M := ModuleCat.of (ZMod 2) (ZMod 2)
  rcases isEmpty_or_nonempty X with h | h
  · cases q with
    | zero =>
      have := ModuleCat.subsingleton_of_isZero (isZero_singularHomologyFunctor_zero_of_isEmpty M X)
      rw [Module.finrank_zero_of_subsingleton]
      exact Nat.zero_le _
    | succ q =>
      have e := ((reducedSingularHomologySuccIso M q).app X).toLinearEquiv
      rw [show Module.finrank (ZMod 2) (intersectionHomology (TopCat.of E) (ZMod 2) A S (q+1)) =
        Module.finrank (ZMod 2) (reducedIntersectionHomology A S (q+1)) from e.finrank_eq.symm]
      omega
  · rw [show Module.finrank (ZMod 2) (intersectionHomology (TopCat.of E) (ZMod 2) A S q) =
      Module.finrank (ZMod 2) (reducedIntersectionHomology A S q) +
        if q = 0 then Module.finrank (ZMod 2) M else 0 from
      ModuleCat.finrank_singularHomology_eq_finrank_reducedSingularHomology_add M q,
      Module.finrank_self]
    split <;> omega

end TopComb.AlgebraicHelly
