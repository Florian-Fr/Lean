module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Sets.Opens

import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.AlgebraicTopology.Singular.Circle
import TopComb.Manifold.OpenSubset

/-!
# First homology of the circle and of its open proper subsets

For the circle `AddCircle (2 * π)` of circumference `2π`:

* `H₁(S¹; R) ≠ 0` for every nontrivial ring `R`, from TauCeti's `H₁(S¹; A) ≅ A`
  (`Circle.singularHomologyOneIso`) and the homeomorphism `AddCircle.homeomorphCircle'`;
* `H₁(U; N) = 0` for every open proper subset `U` and every coefficient module `N`, from the
  vanishing of the top homology of open proper subsets of connected manifolds
  (`TopComb.isZero_singularHomology_opens_of_ne_univ`, Lemma 2.5 of arXiv:2309.16648) applied to
  the `1`-manifold `Circle`.

These are the two homological facts about the circle in the proof of Theorem 2 of
arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride).
-/

@[expose] public section

open AlgebraicTopology CategoryTheory Limits Real

namespace TopComb.AddCircle

/-- The first singular homology of the circle `AddCircle (2 * π)` with coefficients in a
nontrivial ring `R` is nonzero. -/
theorem not_isZero_singularHomology_one (R : Type) [Ring R] [Nontrivial R] :
    ¬ IsZero (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj
      (TopCat.of (AddCircle (2 * π)))) := by
  intro h
  have h' : IsZero (ModuleCat.of R R) :=
    (h.of_iso (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).mapIso
      (TopCat.isoOfHomeo AddCircle.homeomorphCircle').symm)).of_iso
      (Circle.singularHomologyOneIso (ModuleCat.of R R)).symm
  have := ModuleCat.subsingleton_of_isZero h'
  exact one_ne_zero (Subsingleton.elim (1 : R) 0)

/-- The first singular homology of an open proper subset of the circle `AddCircle (2 * π)`
vanishes, with coefficients in any module. -/
theorem isZero_singularHomology_one_of_isOpen_ne_univ {Λ : Type*} [Ring Λ]
    (N : ModuleCat.{0} Λ) {U : Set (AddCircle (2 * π))} (hU : IsOpen U) (hne : U ≠ Set.univ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} Λ) 1).obj N).obj (TopCat.of U)) := by
  let e := AddCircle.homeomorphCircle'
  let V : TopologicalSpace.Opens Circle := ⟨e '' U, e.isOpenMap U hU⟩
  have hV : (V : Set Circle) ≠ Set.univ := by
    intro h
    refine hne (Set.eq_univ_of_forall fun x ↦ ?_)
    have : e x ∈ (V : Set Circle) := h ▸ Set.mem_univ _
    obtain ⟨y, hy, hyx⟩ := this
    rwa [← e.injective hyx]
  have hz := isZero_singularHomology_opens_of_ne_univ (E := EuclideanSpace ℝ (Fin 1)) N
    (finrank_euclideanSpace_fin) V hV le_rfl
  exact hz.of_iso (((singularHomologyFunctor (ModuleCat.{0} Λ) 1).obj N).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of U) (Y := TopCat.of V) (e.image U)))

end TopComb.AddCircle
