module

public import TopComb.Cech.SingularComparisonNaturality
public import TopComb.EulerCharacteristic.SingularComparison
public import TopComb.GCW.LefschetzCompact.DualTrace
public import TopComb.Volovikov.Borel

/-!
# Kernels in Čech and in singular cohomology

For Euclidean neighbourhood retracts the Čech cohomology with coefficients in a field is, naturally,
the dual of the singular homology, and so is the singular cohomology. A map `f : X → Y` of such
spaces is therefore not injective in Čech cohomology in some degree if it is not injective in
singular cohomology in this degree.

* `TopComb.BoxCriterion.cechDualEquiv`: `Ȟⁿ(X; k) ≅ Hom(H_n(X; k), k)`;
* `TopComb.BoxCriterion.cechDualEquiv_cohomologyMap`: this isomorphism is natural;
* `TopComb.BoxCriterion.exists_cech_class_of_singular_class`: the comparison of the kernels.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology TopComb.Cech Module

namespace TopComb.BoxCriterion

variable (k : Type) [Field k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The singular chain complex with coefficients in `k`. -/
abbrev singularComplex (X : Type) [TopologicalSpace X] : ChainComplex (ModuleCat.{0} k) ℕ :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} k)).obj
    (ModuleCat.of k k)).obj (TopCat.of X)

/-- For a Euclidean neighbourhood retract, Čech cohomology with coefficients in a field is the dual
of singular homology. -/
def cechDualEquiv (hX : IsENR X) (n : ℕ) :
    cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, 0} k) n ≃ₗ[k]
      Dual k ((singularComplex k X).homology n) :=
  have := hX.isIso_cechToSingular k (Smith.fieldCoeff.{0, 0} k) n
  (asIso (cechToSingular (TopCat.of X) k (Smith.fieldCoeff.{0, 0} k) n)).toLinearEquiv.trans
    ((LinearEquiv.ofBijective _ (bijective_evalHomology (singularComplex k X)
      (Smith.fieldCoeff.{0, 0} k) n)).trans
      (ModuleCat.homLinearEquiv.trans (LinearEquiv.congrRight ULift.moduleEquiv)))

/-- The isomorphism `TopComb.BoxCriterion.cechDualEquiv` is natural. -/
theorem cechDualEquiv_cohomologyMap (hX : IsENR X) (hY : IsENR Y) (f : C(X, Y)) (n : ℕ)
    (x : cohomology PUnit.{1} Y ∅ (Smith.fieldCoeff.{0, 0} k) n) :
    cechDualEquiv k hX n ((cohomologyMap .rel (Smith.fieldCoeff.{0, 0} k) n f.continuous
        (punit_equivariant _) (empty_subset _)).hom x) =
      (cechDualEquiv k hY n x).comp (HomologicalComplex.homologyMap
        (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} k)).obj
          (ModuleCat.of k k)).map (TopCat.ofHom f)) n).hom := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_comp_cechToSingular (TopCat.ofHom f) k (Smith.fieldCoeff.{0, 0} k) n)) x
  refine LinearMap.ext fun z => ?_
  refine (congrArg (fun y => ULift.down ((evalHomology (singularComplex k X)
    (Smith.fieldCoeff.{0, 0} k) n y).hom z)) h).trans ?_
  exact congrArg (fun y : (singularComplex k X).homology n ⟶ Smith.fieldCoeff.{0, 0} k =>
    ULift.down (y.hom z)) (evalHomology_cohomologyMap (Smith.fieldCoeff.{0, 0} k) n
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} k)).obj
        (ModuleCat.of k k)).map (TopCat.ofHom f)) _)

/-- If a singular class of `Y` that is not zero has the inverse image zero under `f : X → Y`, there
is a Čech class of `Y` with these properties. -/
theorem exists_cech_class_of_singular_class (hX : IsENR X) (hY : IsENR Y) (f : C(X, Y)) {n : ℕ}
    {y : (TopCat.of Y).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n} (hy : y ≠ 0)
    (h : TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      (TopCat.ofHom f) n y = 0) :
    ∃ c : cohomology PUnit.{1} Y ∅ (Smith.fieldCoeff.{0, 0} k) n, c ≠ 0 ∧
      (cohomologyMap .rel (Smith.fieldCoeff.{0, 0} k) n f.continuous
        (punit_equivariant _) (empty_subset _)).hom c = 0 := by
  let s : Dual k ((singularComplex k Y).homology n) :=
    (TopCat.of Y).singularCohomologyDualEquiv (k := k) n y
  refine ⟨(cechDualEquiv k hY n).symm s, fun h0 => hy ?_, ?_⟩
  · rw [LinearEquiv.symm_apply_eq, map_zero] at h0
    exact ((TopCat.of Y).singularCohomologyDualEquiv (k := k) n).map_eq_zero_iff.1 h0
  · refine (cechDualEquiv k hX n).map_eq_zero_iff.1 ?_
    rw [cechDualEquiv_cohomologyMap k hX hY, LinearEquiv.apply_symm_apply]
    have h1 := congrArg ((TopCat.of X).singularCohomologyDualEquiv (k := k) n) h
    rw [TopCat.singularCohomologyDualEquiv_singularCohomologyMap, map_zero] at h1
    exact h1

end TopComb.BoxCriterion
