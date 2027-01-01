module

public import TopComb.PuzzleStability.Forget
public import TopComb.PuzzleStability.Homology

/-!
# Homology of configurations with prescribed rightmost squares

In the all-degree range, the inclusion of the marked space and the
projection to the configuration of free points induce isomorphisms.
-/

@[expose] public section

noncomputable section

open Finset unitInterval ContinuousMap

namespace TopComb.PuzzleStability

variable {n w h : ℕ}

variable {m : ℕ} (l : Fin m ↪ Fin n)

open CategoryTheory AlgebraicTopology

universe u v

variable {A : Type u} [Category.{v} A] [Limits.HasCoproducts.{0} A] [Preadditive A]
    [CategoryWithHomology A] (R : A)

/-- Proposition 2.12 on homology. -/
theorem marked_stable (hw : n ≤ w) (hh : n ≤ h) (k : ℕ) :
    IsIso (((singularHomologyFunctor A k).obj R).map (TopCat.ofHom (marked l w h))) :=
  HomologyInference.isIso_singularHomologyMap A R k ⟨markedEquiv l hw hh,rfl⟩

/-- Proposition 2.13 on homology. -/
theorem forget_stable (k : ℕ) :
    IsIso (((singularHomologyFunctor A k).obj R).map (TopCat.ofHom (forget l))) :=
  HomologyInference.isIso_singularHomologyMap A R k ⟨forgetEquiv l,rfl⟩

/-- The free point coordinates compute homology in the range of Proposition 2.12. -/
theorem free_stable (hw : n ≤ w) (hh : n ≤ h) (k : ℕ) :
    IsIso (((singularHomologyFunctor A k).obj R).map
      (TopCat.ofHom ((forget l).comp (marked l w h)))) :=
  HomologyInference.isIso_singularHomologyMap A R k ⟨freeEquiv l hw hh,rfl⟩

/-- Theorem 1.3 in degree zero with integral coefficients. -/
theorem integral_zero (hn : n+2 ≤ w*h) (hw : 2 ≤ w) (hh : 2 ≤ h) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (inclusion n w h))) :=
  zero (ModuleCat.of ℤ ℤ) hn hw hh

/-- Theorem 1.5 with the further size condition of Proposition 2.1. -/
theorem integral_one (hw : n ≤ w) (hh : n ≤ h) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (inclusion n w h))) :=
  stable (ModuleCat.of ℤ ℤ) hw hh 1

end TopComb.PuzzleStability
