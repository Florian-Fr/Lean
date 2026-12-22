module

public import TopComb.Cech.SphereHalves
public import TopComb.Cech.EuclideanSpheres
public import TopComb.Cech.UnitSpheres
public import TopComb.Homotopy.Sphere
public import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Round spheres are integral Čech cohomology spheres

The unit sphere of a real normed space of finite dimension `m + 1`, `m > 0`, is an integral Čech
cohomology `m`-sphere (`TopComb.Cech.IsIntCohomologySphere`), the form in which the round spheres
`S²ⁿ⁻¹` enter Section V.9 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972).

* `Cech.isIntCohomologySphere_of_relPoint`: a Hausdorff space `X` with a point `x₀` such that
  `Ȟⁱ(X, x₀; ℤ)` is `ℤ` for `i = m > 0` and `0` otherwise is an integral Čech cohomology
  `m`-sphere. The restriction `Ȟⁱ(X; ℤ) → Ȟⁱ(x₀; ℤ)` is onto (split by `X → pt`), so the exact
  sequence of the closed pair `(X, x₀)` gives `Ȟⁱ(X, x₀; ℤ) ≅ Ȟⁱ(X; ℤ)` for `i > 0` and
  `Ȟ⁰(X; ℤ) ≅ Ȟ⁰(pt; ℤ)`.
* `Cech.isIntCohomologySphere_onePoint`: `(ℝᵐ)⁺` for `m > 0`, from
  `Cech.euclideanSphereEquiv`.
* `Cech.isIntCohomologySphere_sphere`: the unit sphere of a real normed space of dimension
  `m + 1`, through stereographic projection and radial projection.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits Module Metric

namespace TopComb.Cech

universe u

attribute [local instance 2000] ModuleCat.instLinear

section RelPoint

variable {X : Type u} [TopologicalSpace X] (x₀ : X)

/-- `Ȟ⁰` of a one-point space is `ℤ`. -/
def cohomologySingletonZeroEquiv :
    cohomology PUnit.{1} ({x₀} : Set X) ∅ intCoeff.{u} 0 ≃ₗ[ℤ] ℤ :=
  ((cohomologyIsoOfHomeomorph (k := .rel) intCoeff.{u} 0
    (Homeomorph.homeomorphOfUnique ({x₀} : Set X) PUnit.{u + 1}) (A := ∅) (B := ∅)
    rfl).toLinearEquiv.symm.trans (pointEquiv (R := ℤ) intCoeff.{u})).trans ULift.moduleEquiv

variable {x₀} [T2Space X]

/-- **A space whose cohomology relative to a point is that of a sphere** is an integral Čech
cohomology sphere: if `X` is Hausdorff, `x₀ ∈ X`, `m > 0` and `Ȟⁱ(X, x₀; ℤ)` is `ℤ` for `i = m`
and `0` otherwise, then `X` is an integral Čech cohomology `m`-sphere. -/
theorem isIntCohomologySphere_of_relPoint {m : ℕ} (hm : m ≠ 0)
    (h : ∀ i, Nonempty (cohomology PUnit.{1} X {x₀} intCoeff.{u} i ≃ₗ[ℤ]
      (Fin (if i = m then 1 else 0) → ℤ))) :
    IsIntCohomologySphere X m := by
  have hS : IsClosed ({x₀} : Set X) := isClosed_singleton
  have hsurj := surjective_cohomologyRestriction_singleton (X := X) intCoeff.{u} x₀
  intro i
  rcases i with _ | i
  · -- degree `0`: the restriction is an isomorphism onto `Ȟ⁰(x₀; ℤ) ≅ ℤ`
    have hsub : Subsingleton (cohomology PUnit.{1} X {x₀} intCoeff.{u} 0) := by
      obtain ⟨e⟩ := h 0
      have : Subsingleton (Fin (if 0 = m then 1 else 0) → ℤ) := by
        simp only [Ne.symm hm, ↓reduceIte]
        infer_instance
      exact e.toEquiv.subsingleton
    have hinj : Function.Injective (cohomologyRestriction ({x₀} : Set X) intCoeff.{u} 0).hom := by
      refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
      obtain ⟨w, rfl⟩ := (exact_closedPair₁ ({x₀} : Set X) intCoeff.{u} 0 hS z).1 hz
      rw [Subsingleton.elim w 0, map_zero]
    refine ⟨((LinearEquiv.ofBijective _ ⟨hinj, hsurj 0⟩).trans
      (cohomologySingletonZeroEquiv x₀)).trans ((LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm.trans
        (LinearEquiv.funCongrLeft ℤ ℤ (finCongr (by simp [Ne.symm hm]))))⟩
  · -- degree `i + 1`: `Ȟⁱ⁺¹(X, x₀) ≅ Ȟⁱ⁺¹(X)`
    have := subsingleton_cohomology_singleton intCoeff.{u} x₀ i
    have hδ : ∀ y, (closedConnecting ({x₀} : Set X) intCoeff.{u} i hS).hom y = 0 := fun y => by
      obtain ⟨z, rfl⟩ := hsurj i y
      exact (exact_closedPair₂ ({x₀} : Set X) intCoeff.{u} i hS _).2 ⟨z, rfl⟩
    have hinj : Function.Injective
        (cohomologyMapOfSubset PUnit.{1} .rel (empty_subset ({x₀} : Set X)) intCoeff.{u}
          (i + 1)).hom := by
      refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
      obtain ⟨w, rfl⟩ := (exact_closedPair₃ ({x₀} : Set X) intCoeff.{u} i hS z).1 hz
      exact hδ w
    have hsj : Function.Surjective
        (cohomologyMapOfSubset PUnit.{1} .rel (empty_subset ({x₀} : Set X)) intCoeff.{u}
          (i + 1)).hom := fun z =>
      (exact_closedPair₁ ({x₀} : Set X) intCoeff.{u} (i + 1) hS z).1 (Subsingleton.elim _ _)
    obtain ⟨e⟩ := h (i + 1)
    exact ⟨(LinearEquiv.ofBijective _ ⟨hinj, hsj⟩).symm.trans (e.trans
      (LinearEquiv.funCongrLeft ℤ ℤ (finCongr (by simp))))⟩

end RelPoint

section Spheres

/-- **`(ℝᵐ)⁺` is an integral Čech cohomology `m`-sphere** for `m > 0`. -/
theorem isIntCohomologySphere_onePoint {m : ℕ} (hm : m ≠ 0) :
    IsIntCohomologySphere (OnePoint (EuclideanSpace ℝ (Fin m))) m := by
  refine isIntCohomologySphere_of_relPoint (x₀ := OnePoint.infty) hm fun i => ?_
  by_cases hi : i = m
  · subst hi
    exact ⟨(euclideanSphereEquiv intCoeff.{0} i).trans (ULift.moduleEquiv.trans
      ((LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm.trans
        (LinearEquiv.funCongrLeft ℤ ℤ (finCongr (by simp)))))⟩
  · have := subsingleton_cohomology_euclideanSphere intCoeff.{0} m hi
    have : Subsingleton (Fin (if i = m then 1 else 0) → ℤ) := by
      simp only [hi, ↓reduceIte]
      infer_instance
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- **The unit sphere of a real normed space of dimension `m + 1`, `m > 0`, is an integral Čech
cohomology `m`-sphere.** -/
theorem isIntCohomologySphere_sphere {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hm : m ≠ 0) (hE : finrank ℝ E = m + 1) :
    IsIntCohomologySphere (sphere (0 : E) 1) m := by
  have e₁ : OnePoint (EuclideanSpace ℝ (Fin m)) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  have L : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] E :=
    (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [hE])).some
  exact (isIntCohomologySphere_onePoint hm).of_homeomorph (e₁.trans (unitSphereHomeomorph L))

end Spheres

end TopComb.Cech
