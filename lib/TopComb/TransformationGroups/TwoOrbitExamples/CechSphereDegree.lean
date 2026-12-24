module

public import TopComb.Cech.ManifoldSingularIso
public import TopComb.Cech.Bockstein
public import TopComb.LensSpace.MapDegree
public import TopComb.TransformationGroups.UnitaryOverDiskChernCircle

/-!
# The degree of a map of spheres in Čech cohomology

* `TopComb.Cech.intPull_eq_sphereDegree_smul`: a map `f : Sᵏ → Sᵏ`, `k ≥ 2`, acts on
  `Ȟᵏ(Sᵏ; ℤ)` by the multiplication with its degree.
* `TopComb.Cech.natAbs_sphereDegree_eq_one`: if `f^*` is onto in degree `k`, then `deg f = ±1`.

This is the cohomology of spheres that is used in G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), Example V.5.2 (p. 252).
-/

@[expose] public section

noncomputable section

open Metric CategoryTheory Module

namespace TopComb.Cech

/- The cochains over `ℤ` are built with the `ℤ`-linear structure of `ModuleCat ℤ`. -/
attribute [local instance 2000] ModuleCat.instLinear

/-- The isomorphism of the coefficients `ULift ℤ` with `ℤ`. -/
def intCoeffIso : intCoeff.{0} ≅ Fundamental.Z :=
  (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso

/-- Integral singular cohomology with the coefficients `ULift ℤ` is integral singular
cohomology. -/
def singularIntIso (X : Type) [TopologicalSpace X] (n : ℕ) :
    singularCohomologyOf (TopCat.of X) ℤ intCoeff.{0} n ≅ integralCohomology X n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    (((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)).linearYonedaObjFunctor ℤ).mapIso intCoeffIso)

theorem singularIntIso_naturality {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (x : singularCohomologyOf (TopCat.of Y) ℤ intCoeff.{0} n) :
    (singularIntIso X n).hom.hom ((singularMap ℤ intCoeff.{0} n (TopCat.ofHom f)).hom x) =
      integralPullback f n ((singularIntIso Y n).hom.hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (Smith.cohomologyMap_comp_homologyMap_linearYonedaObjMap
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)) intCoeffIso.hom n)) x

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ}

/-- The comparison of the integral Čech and singular cohomology of the sphere `S(V)`. -/
theorem bijective_sphere_cechToInt (hV : finrank ℝ V = n + 3) (i : ℕ) :
    Function.Bijective fun x : IntCohomology (sphere (0 : V) 1) i =>
      (singularIntIso (sphere (0 : V) 1) i).hom.hom
        ((cechToSingular (TopCat.of (sphere (0 : V) 1)) ℤ intCoeff.{0} i).hom x) := by
  have : Fact (finrank ℝ V = n + 2 + 1) := ⟨hV⟩
  have := isIso_cechToSingular_of_chartedSpace (E := EuclideanSpace ℝ (Fin (n + 2)))
    (X := sphere (0 : V) 1) ℤ intCoeff.{0} i
  exact (ConcreteCategory.bijective_of_isIso (singularIntIso (sphere (0 : V) 1) i).hom).comp
    (ConcreteCategory.bijective_of_isIso
      (cechToSingular (TopCat.of (sphere (0 : V) 1)) ℤ intCoeff.{0} i))

/-- **The degree in Čech cohomology**: a map `f : Sᵏ → Sᵏ`, `k ≥ 2`, acts on `Ȟᵏ(Sᵏ; ℤ)` by the
multiplication with its degree. -/
theorem intPull_eq_sphereDegree_smul [Nontrivial V] (hV : finrank ℝ V = n + 3)
    (f : C(sphere (0 : V) 1, sphere (0 : V) 1)) (x : IntCohomology (sphere (0 : V) 1) (n + 2)) :
    intPull f (n + 2) x = f.sphereDegree • x := by
  apply (bijective_sphere_cechToInt hV (n + 2)).1
  have h1 : (cechToSingular (TopCat.of (sphere (0 : V) 1)) ℤ intCoeff.{0} (n + 2)).hom
      (intPull f (n + 2) x) = (singularMap ℤ intCoeff.{0} (n + 2) (TopCat.ofHom f)).hom
        ((cechToSingular (TopCat.of (sphere (0 : V) 1)) ℤ intCoeff.{0} (n + 2)).hom x) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (cechMap_comp_cechToSingular ℤ intCoeff.{0} (n + 2) (TopCat.ofHom f))) x
  beta_reduce
  rw [h1, singularIntIso_naturality, integralPullback_eq_sphereDegree_smul hV]
  refine (map_zsmul (singularIntIso (sphere (0 : V) 1) (n + 2)).hom.hom _ _).symm.trans ?_
  exact congrArg _ (map_zsmul
    (cechToSingular (TopCat.of (sphere (0 : V) 1)) ℤ intCoeff.{0} (n + 2)).hom _ x).symm

/-- **`Ȟᵏ(Sᵏ; ℤ) ≅ ℤ`** for `k ≥ 2`. -/
theorem nonempty_sphere_intCohomologyEquiv (hV : finrank ℝ V = n + 3) :
    Nonempty (IntCohomology (sphere (0 : V) 1) (n + 2) ≃+ ℤ) := by
  obtain ⟨o⟩ := nonempty_sphere_cohomologyOrientation hV
  exact ⟨(AddEquiv.ofBijective (((singularIntIso (sphere (0 : V) 1) (n + 2)).hom.hom.comp
    (cechToSingular (TopCat.of (sphere (0 : V) 1)) ℤ intCoeff.{0} (n + 2)).hom).toAddMonoidHom)
      (bijective_sphere_cechToInt hV (n + 2))).trans o.toAddEquiv⟩

/-- **A map `f : Sᵏ → Sᵏ`, `k ≥ 2`, with `f^*` onto in `Ȟᵏ(Sᵏ; ℤ)` has degree `±1`.** -/
theorem natAbs_sphereDegree_eq_one [Nontrivial V] (hV : finrank ℝ V = n + 3)
    {f : C(sphere (0 : V) 1, sphere (0 : V) 1)}
    (hf : Function.Surjective (intPull f (n + 2))) : f.sphereDegree.natAbs = 1 := by
  obtain ⟨e⟩ := nonempty_sphere_intCohomologyEquiv hV
  obtain ⟨x, hx⟩ := hf (e.symm 1)
  have h := congrArg e hx
  rw [intPull_eq_sphereDegree_smul hV, map_zsmul, e.apply_symm_apply, smul_eq_mul] at h
  exact Int.isUnit_iff_natAbs_eq.1 (IsUnit.of_mul_eq_one _ h)

end TopComb.Cech
