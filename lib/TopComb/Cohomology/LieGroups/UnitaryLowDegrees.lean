module

public import TopComb.Cohomology.LieGroups.UnitaryDetection
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.LieGroups.UnitaryDeterminant
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Singular
public import TopComb.Homotopy.UnitaryStability

public section

/-!
# Low-degree cohomology of unitary groups

The degree-three generator stabilizes from the unit quaternions through
all higher unitary groups. Its product with the determinant circle class gives
a degree-four class generated in degrees at most three.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/UnitaryLowDegrees.lean` (general part).
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory TauCeti Postnikov ContinuousMap
attribute [local instance 1500] ModuleCat.instLinear

/-- In every rank at least two, the third cohomology of the unitary group
with coefficients in an abelian group is that coefficient group. -/
theorem unitary_degree_three (n : ℕ) (hn : 2 ≤ n) (M : ModuleCat.{0} ℤ) :
    Nonempty (H (Unitary n) M 3 ≃ₗ[ℤ] M) := by
  induction n, hn using Nat.le_induction with
  | base =>
    let i := (0 : Fin 2)
    let r := LinearEquiv.ofBijective (pull (specialUnitaryRetraction i) M 3).hom
      (unitary_retraction_bijective_degree_three i M)
    let f : TopCat.sphere.{0} 3 ≃ₜ SU 2 := Homeomorph.ulift.trans specialUnitaryTwoSphere.symm
    have : IsIso (pull f.toHomotopyEquiv.toFun M 3) :=
      f.toHomotopyEquiv.isIso_singularCohomologyMap integers ℤ M 3
    exact ⟨r.symm.trans ((asIso (pull f.toHomotopyEquiv.toFun M 3)).toLinearEquiv.trans
      (singularCohomologyTopCatSphereEquiv ℤ M 2))⟩
  | succ m hm ih =>
    obtain ⟨e⟩ := ih
    let f := unitaryBlockInclusion m
    have : IsIso (pull f M 3) := (unitary_block_connected m).isIso_singularCohomologyMap
      ℤ ℤ M (show 3 < 2*m by omega)
    have h : Nonempty (H (Unitary (1+m)) M 3 ≃ₗ[ℤ] M) :=
      ⟨(asIso (pull f M 3)).toLinearEquiv.trans e⟩
    exact (congrArg (fun j => Nonempty (H (Unitary j) M 3 ≃ₗ[ℤ] M)) (Nat.add_comm 1 m)).mp h

/-- Degree three of the special unitary group with arbitrary abelian coefficients. -/
theorem special_unitary_degree_three (n : ℕ) (hn : 2 ≤ n) (M : ModuleCat.{0} ℤ) :
    Nonempty (H (SU n) M 3 ≃ₗ[ℤ] M) := by
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨e⟩ := unitary_degree_three n hn M
  exact ⟨(LinearEquiv.ofBijective (pull (specialUnitaryRetraction i) M 3).hom
    (unitary_retraction_bijective_degree_three i M)).trans e⟩

/-- For `n ≥ 2`, `H³(SU(n); ℤ)` has a nonzero class. -/
theorem exists_su_three {n : ℕ} (hn : 2 ≤ n) : ∃ x : H (SU n) integers 3, x ≠ 0 := by
  obtain ⟨e⟩ := special_unitary_degree_three n hn integers
  exact ⟨e.symm (1 : ℤ), (map_ne_zero_iff e.symm e.symm.injective).mpr one_ne_zero⟩

end TopComb.Geometry
