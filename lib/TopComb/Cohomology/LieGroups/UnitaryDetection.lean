module

public import TopComb.Homotopy.UnitaryStability
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
public import TopComb.Cohomology.LieGroups.ChernSuspension
public import TopComb.Cohomology.LieGroups.UnitaryDeterminant
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Singular

public section

/-!
# Degree-three classes on unitary groups

Degree-three classes on the unitary group come from the special unitary
group, and the two maps between the groups identify degree-three cohomology.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/UnitaryDetection.lean`.
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory MonoidalCategory TauCeti Postnikov ContinuousMap
attribute [local instance 1500] ModuleCat.instLinear

/-- All degree-three classes on the unitary group come from the special unitary factor
of the determinant splitting, for any abelian coefficient group. -/
theorem unitary_degree_three_from_special {n : ℕ} (i : Fin n) (M : ModuleCat.{0} ℤ) :
    Function.Surjective (pull (specialUnitaryRetraction i) M 3) := by
  let Z := _root_.TopCat.of (SU n)
  let c : Circle ≃ₜ TopCat.sphere.{0} 1 :=
    EuclideanSpace.sphereHomeomorphCircle.symm.trans Homeomorph.ulift.symm
  let e := (unitaryDetHomeomorph i).trans (c.prodCongr (Homeomorph.refl (SU n)))
  let p : C(TopCat.sphere.{0} 1 × SU n, SU n) := ContinuousMap.snd
  have proj : p.comp e.toHomotopyEquiv.toFun = specialUnitaryRetraction i :=
    ContinuousMap.ext (unitaryDetHomeomorph_snd i)
  intro x
  let v := pull e.symm.toHomotopyEquiv.toFun M 3 x
  obtain ⟨y, hy⟩ := (TopCat.mem_range_singularCohomologyMap_snd_sphere_iff
    (k := ℤ) (M := M) (n := 2) (d := 0) Z v).2
    ((special_unitary_degree_two_vanishes n (Nat.zero_lt_of_lt i.isLt) M).elim _ _)
  change pull p M 3 y = v at hy
  refine ⟨y, ?_⟩
  rw [← proj, pull_comp, hy]
  change pull e.toHomotopyEquiv.toFun M 3 (pull e.symm.toHomotopyEquiv.toFun M 3 x) = x
  rw [← pull_comp]
  have idmap : e.symm.toHomotopyEquiv.toFun.comp e.toHomotopyEquiv.toFun = ContinuousMap.id _ :=
    ContinuousMap.ext e.symm_apply_apply
  rw [idmap]
  simp [pull]

/-- The two special unitary maps identify degree-three cohomology in every positive rank. -/
theorem unitary_retraction_bijective_degree_three {n : ℕ} (i : Fin n) (M : ModuleCat.{0} ℤ) :
    Function.Bijective (pull (specialUnitaryRetraction i) M 3) := by
  refine ⟨?_, unitary_degree_three_from_special i M⟩
  intro x y h
  have comp : (specialUnitaryRetraction i).comp (suInclusion n) = ContinuousMap.id _ :=
    ContinuousMap.ext (specialPart_inclusion i)
  have hx := pull_comp (suInclusion n) (specialUnitaryRetraction i) M 3 x
  have hy := pull_comp (suInclusion n) (specialUnitaryRetraction i) M 3 y
  rw [comp] at hx hy
  simpa [pull] using hx.trans ((congrArg (pull (suInclusion n) M 3) h).trans hy.symm)

end TopComb.Geometry
