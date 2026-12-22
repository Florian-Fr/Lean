module

public import TopComb.GCW.FundamentalCellular

/-!
# The fundamental class of an (n−1)-connected space

The universal coefficient theorem realizes every map from the integral homology
of the target to a coefficient module. In degree n at least two, for an
(n−1)-connected target the realizing class is unique. Taking the inverse Hurewicz
isomorphism gives tom Dieck's fundamental class with homotopy group coefficients.
An identification of the homotopy group with the integers gives the integral
class used to define degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti AlgebraicTopology

namespace TopComb.Fundamental

/-- The singular homology functor with coefficients R, evaluated on a space. -/
abbrev homology {k : Type} [CommRing k] (R : ModuleCat.{0} k) (T : TopCat.{0}) (n : ℕ) :=
  ((singularHomologyFunctor (ModuleCat.{0} k) n).obj R).obj T

section Classes

variable {k : Type} [CommRing k] [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1]
  {R M : ModuleCat.{0} k} [Module.Projective k R] {T U : TopCat.{0}} {n : ℕ}

/-- A class with prescribed evaluation on homology, chosen by universal coefficients. -/
def classOf (e : homology R T n ⟶ M) : T.singularCohomology R k M n :=
  T.singularKroneckerSection R M n e

theorem eval_classOf (e : homology R T n ⟶ M) :
    T.singularKronecker k n (classOf e) = e :=
  T.singularKronecker_singularKroneckerSection R M n e

/-- The pullback of the class with given evaluation along a map into the target. -/
def pull (e : homology R T n ⟶ M) (f : U ⟶ T) : U.singularCohomology R k M n :=
  TopCat.singularCohomologyMap f n (classOf e)

theorem eval_pull (e : homology R T n ⟶ M) (f : U ⟶ T) :
    U.singularKronecker k n (pull e f) =
      SSet.homologyMap (TopCat.toSSet.map f) R n ≫ e := by
  unfold pull
  rw [TopCat.singularKronecker_naturality, eval_classOf]
  rfl

theorem pull_comp {V : TopCat.{0}} (e : homology R T n ⟶ M) (f : U ⟶ T) (g : V ⟶ U) :
    pull e (g ≫ f) = TopCat.singularCohomologyMap g n (pull e f) := by
  unfold pull
  rw [TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply]

theorem pull_eq_of_homotopy (e : homology R T n ⟶ M) {f g : U ⟶ T}
    (H : TopCat.Homotopy f g) : pull e f = pull e g := by
  unfold pull
  rw [H.congr_singularCohomologyMap R k M]

end Classes

section Fundamental

-- Use the same module-category linear structure as the universal coefficient theorem.
attribute [local instance 2000] ModuleCat.instLinear

variable {Y : Type} [TopologicalSpace Y] {m : ℕ} {y : Y}

/-- The abelian homotopy group, written additively and regarded as a ℤ-module. -/
abbrev piModule (m : ℕ) (y : Y) : ModuleCat.{0} ℤ :=
  ModuleCat.of ℤ (Additive (HomotopyGroup (Fin (m + 2)) Y y))

variable (hY : ∀ i < m + 2, Subsingleton (HomotopyGroup (Fin i) Y y))

/-- The inverse integral Hurewicz isomorphism as an isomorphism of modules. -/
def inverseHurewicz : homology Z (TopCat.of Y) (m + 2) ≅ piModule m y :=
  (HomotopyGroup.hurewiczAddEquiv hY).symm.toIntLinearEquiv.toModuleIso

/-- The fundamental class with values in the homotopy group. -/
def fundamentalClass :
    (TopCat.of Y).singularCohomology Z ℤ (piModule m y) (m + 2) :=
  classOf (R := Z) (T := TopCat.of Y) (n := m + 2) (inverseHurewicz hY).hom

theorem eval_fundamentalClass :
    (TopCat.of Y).singularKronecker ℤ (m + 2) (fundamentalClass hY) =
      (inverseHurewicz hY).hom :=
  eval_classOf (R := Z) (T := TopCat.of Y) (n := m + 2) _

include hY in
/-- Vanishing of lower homology makes the Kronecker map injective in degree n. -/
theorem classOf_unique {M : ModuleCat.{0} ℤ} (e : homology Z (TopCat.of Y) (m + 2) ⟶ M)
    (u : (TopCat.of Y).singularCohomology Z ℤ M (m + 2))
    (hu : (TopCat.of Y).singularKronecker ℤ (m + 2) u = e) :
    u = classOf (R := Z) (T := TopCat.of Y) (n := m + 2) e := by
  have := (isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup
    (X := TopCat.of Y) (x := y) hY ℤ (m := m + 1) (by omega) (by omega)).projective
  exact ((TopCat.of Y).singularKronecker_bijective_succ_of_projective_homology Z M
    (m + 1)).1 (hu.trans (eval_classOf (R := Z) (T := TopCat.of Y) (n := m + 2) e).symm)

theorem fundamentalClass_unique
    (u : (TopCat.of Y).singularCohomology Z ℤ (piModule m y) (m + 2))
    (hu : (TopCat.of Y).singularKronecker ℤ (m + 2) u = (inverseHurewicz hY).hom) :
    u = fundamentalClass hY :=
  classOf_unique hY _ u hu

/-- If the homotopy group is infinite cyclic, a choice of identification
specifies the integral generator used to measure degree. -/
def degreeIso (e : piModule m y ≅ Z) : homology Z (TopCat.of Y) (m + 2) ≅ Z :=
  inverseHurewicz hY ≪≫ e

/-- The degree of a map into a target with a chosen generator of its infinite
cyclic homotopy group, as a class in integral cohomology of the source. -/
def degree (e : piModule m y ≅ Z) {T : TopCat.{0}} (f : T ⟶ TopCat.of Y) :
    T.singularCohomology Z ℤ Z (m + 2) :=
  pull (R := Z) (n := m + 2) (degreeIso hY e).hom f

end Fundamental

end TopComb.Fundamental
