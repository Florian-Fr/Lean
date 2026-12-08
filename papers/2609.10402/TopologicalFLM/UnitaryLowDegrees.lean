module

public import TopologicalFLM.UnitaryDetection

/-! The degree-three generator stabilizes from the unit quaternions through
all higher unitary groups. Its product with the determinant circle class gives
a degree-four class generated in degrees at most three. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry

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

private theorem exists_su_three {n : ℕ} (hn : 2 ≤ n) : ∃ x : H (SU n) integers 3, x ≠ 0 := by
  obtain ⟨e⟩ := special_unitary_degree_three n hn integers
  exact ⟨e.symm (1 : ℤ), (map_ne_zero_iff e.symm e.symm.injective).mpr one_ne_zero⟩

/-- The integral degree-three class gives the degree-three vertex estimate in all ranks at least two. -/
theorem special_unitary_three_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    {n : ℕ} (hn : 2 ≤ n) (e : HomotopyEquiv K.Realization (SU n)) :
    Estimates 3 3 (Fintype.card V) := by
  obtain ⟨x, hx⟩ := exists_su_three hn
  exact homotopy_generated_bound K (nodes K (by decide) (pull_ne e hx)) e (.input _ le_rfl) hx

/-- In all ranks at least two the cup of the determinant and degree-three generators
gives the degree-four vertex estimate for the unitary group. -/
theorem unitary_four_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    {n : ℕ} (hn : 2 ≤ n) (e : HomotopyEquiv K.Realization (Unitary n)) :
    Estimates 3 4 (Fintype.card V) := by
  obtain ⟨x, hx⟩ := exists_su_three hn
  let i : Fin n := ⟨0, by omega⟩
  let c : Circle ≃ₜ TopCat.sphere.{0} 1 :=
    EuclideanSpace.sphereHomeomorphCircle.symm.trans Homeomorph.ulift.symm
  let h := (unitaryDetHomeomorph i).trans (c.prodCongr (Homeomorph.refl (SU n)))
  let f := e.trans h.toHomotopyEquiv
  obtain ⟨z, hz, hne⟩ := add_factor (_root_.TopCat.of (SU n)) (d := 0) (r := 3) (by decide)
    x (.input _ le_rfl) hx
  exact homotopy_generated_bound K (nodes K (by decide) (pull_ne f hne)) f hz hne

end TopologicalFLM.Geometry
