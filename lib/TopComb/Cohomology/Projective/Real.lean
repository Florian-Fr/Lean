module

public import TopComb.Cohomology.DoubleCover.SheetPowers
public import TopComb.Index.Antipodal
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
public import TopComb.Cohomology.DoubleCover.Class
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Powers

public section

/-!
# Powers of the generator of `H¹(ℝPᵈ; F₂)`

`realProjectiveGenerator d`, the class of the antipodal cover of `ℝPᵈ`, and its powers: nonzero
exactly in the positive degrees at most `d` (`real_projective_power_ne_zero_iff`).

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/RealProjectivePowers.lean`.
-/

noncomputable section

namespace TopComb.Geometry

open CategoryTheory TauCeti Postnikov Examples Topology
open scoped LinearAlgebra.Projectivization

private theorem antipodalCover (d : ℕ) : IsQuotientCoveringMap (projection d) ℤˣ :=
  RealProjectiveSpace.isQuotientCoveringMap_mk d

/-- The degree-one mod-two class of the antipodal cover of real projective space. -/
def realProjectiveGenerator (d : ℕ) : Class (RP d) (ZMod 2) 1 :=
  ModTwoCover.sheetClass (antipodalCover d) (Height.DoubleCover.chosenLabel (antipodalCover d))

theorem sphere_vanishing (d i : ℕ) (hi : 0 < i) (hd : i < d) :
    Subsingleton (Class (Sphere d) (ZMod 2) i) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  let e : TopCat.sphere.{0} d ≃ₜ Sphere d := Homeomorph.ulift
  have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_topCatSphere_of_ne ℤ
    (co (ZMod 2)) d q (by omega))
  refine ⟨fun a b ↦ sub_eq_zero.mp (by
    by_contra h
    exact pull_ne e.toHomotopyEquiv h (Subsingleton.elim _ _))⟩

/-- The same generator has nonzero powers in exactly the positive degrees at most `d`.
`posPower x j` is the (j+1)-st cup power. -/
theorem real_projective_power_ne_zero_iff (d j : ℕ) :
    posPower (realProjectiveGenerator d) j ≠ 0 ↔ j < d := by
  constructor
  · contrapose!
    intro hj
    let _ := RealProjectiveSpace.cwComplex d
    have h := isZero_singularCohomology_univ_of_isEmpty_cell_gt (RP d) integers (co (ZMod 2))
      (d := d) (fun _ hm ↦ ⟨fun t ↦ (Nat.not_le_of_gt hm) (RealProjectiveSpace.le_of_cell_cwComplex (n := d) t)⟩)
      (n := 1*(j+1)) (by omega)
    exact (ModuleCat.subsingleton_of_isZero h).elim _ _
  · intro hj
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (d+1))) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin, Nat.one_lt_cast]
      omega
    have : PathConnectedSpace (Sphere d) := isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere hrank 0 zero_le_one)
    exact ModTwoCover.sheet_powers (antipodalCover d) _ (sphere_vanishing d) j hj

end TopComb.Geometry
