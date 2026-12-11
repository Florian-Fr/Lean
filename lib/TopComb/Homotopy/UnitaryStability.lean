module

public import TopComb.Cohomology.LieGroups.UnitaryDeterminant
public import TopComb.Homotopy.ComplexStiefel
public import TopComb.Cohomology.LieGroups.ChernSuspension
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Singular

public section

/-!
# Stability of unitary groups

The unitary frame fibration identifies the homotopy fiber of the map to
the first column with the smaller unitary group. Its stable range computes
degree two and makes the determinant splitting an isomorphism in degree three.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/UnitaryStability.lean`. It adapts the block-inclusion argument of TauCeti's
`Topology/Grassmannian/StiefelFibration/Stability.lean` to the unitary group (TauCetiProject/TauCeti
@ d91980bd, Apache-2.0, copyright (c) 2026 the Tau Ceti contributors).
-/

noncomputable section

namespace TopComb.Geometry

open CategoryTheory TauCeti Postnikov ContinuousMap
attribute [local instance 1500] ModuleCat.instLinear
open scoped InnerProductSpace

/-- The inclusion of a unitary group as the lower diagonal block of a larger one. -/
def unitaryBlockMap (r m : ℕ) : C(Unitary m, Unitary (r+m)) :=
  ⟨Matrix.UnitaryGroup.fromBlocksOne ℂ r m, Matrix.UnitaryGroup.continuous_fromBlocksOne m⟩

@[simp] theorem unitaryBlockMap_one (r m : ℕ) : unitaryBlockMap r m 1 = 1 :=
  map_one (Matrix.UnitaryGroup.fromBlocksOne ℂ r m)

abbrev unitaryBlockInclusion (m : ℕ) := unitaryBlockMap 1 m

/-- The complex Stiefel fibration gives the stable range for a block inclusion of any size. -/
theorem unitary_blocks_connected (r m : ℕ) : (unitaryBlockMap r m).IsNConnected (2*m) := by
  let p : _root_.TopCat.of (Unitary (r+m)) ⟶ _root_.TopCat.of (finiteOrthonormalFrame ℂ r (r+m)) :=
    _root_.TopCat.ofHom ⟨unitaryFrameMap r m, continuous_unitaryFrameMap ℂ r m⟩
  let b := unitaryFrameMap r m (1 : Unitary (r+m))
  have hf : (p.fiberι b).hom.IsNConnected (2*m) := by
    apply TauCeti.TopCat.isNConnected_fiberι_of_mem_serreFibrations
      (p := p) unitaryFrameMap_mem_serreFibrations
    intro k hk
    exact complex_stiefel_homotopy_vanishes (Nat.le_add_right r m) (by simpa using hk) b
  let φ := unitaryFrameFiberHomeomorph ℂ r m
  convert hf.comp (φ.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected (2*m)) using 1
  ext A : 1
  exact (coe_unitaryFrameFiberHomeomorph_apply A).symm.trans (TopCat.Hom.fiberι_apply p b (φ A)).symm

/-- Stability for consecutive unitary groups. -/
theorem unitary_block_connected (m : ℕ) : (unitaryBlockInclusion m).IsNConnected (2*m) :=
  unitary_blocks_connected 1 m

/-- `H²(U(n); M) = 0` for every positive rank and every abelian coefficient group. -/
theorem unitary_degree_two_vanishes (n : ℕ) (hn : 0 < n) (M : ModuleCat.{0} ℤ) :
    Subsingleton (H (Unitary n) M 2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    let h : TopCat.sphere.{0} 1 ≃ₜ Unitary 1 := Homeomorph.ulift.trans
      (EuclideanSpace.sphereHomeomorphCircle.trans (Matrix.UnitaryGroup.detCircleEquivOfUnique (Fin 1)).symm.toHomeomorph)
    have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_topCatSphere_of_ne ℤ M 1 1 (by decide))
    exact ⟨fun x y => sub_eq_zero.mp (by
      by_contra hxy
      exact pull_ne h.toHomotopyEquiv hxy (Subsingleton.elim _ _))⟩
  | succ m hm ih =>
    have inj := (ModuleCat.mono_iff_injective _).mp
      ((unitary_block_connected m).mono_singularCohomologyMap ℤ ℤ M (show 2 ≤ 2*m by omega))
    have hz : Subsingleton (H (Unitary (1+m)) M 2) :=
      ⟨fun x y => @inj x y (ih.elim _ _)⟩
    exact (congrArg (fun j => Subsingleton (H (Unitary j) M 2)) (Nat.add_comm 1 m)).mp hz

/-- The unitary retraction gives the same vanishing for `SU(n)`. -/
theorem special_unitary_degree_two_vanishes (n : ℕ) (hn : 0 < n) (M : ModuleCat.{0} ℤ) :
    Subsingleton (H (SU n) M 2) := by
  let i : Fin n := ⟨0, hn⟩
  let r := specialUnitaryRetraction i
  have comp : r.comp (suInclusion n) = ContinuousMap.id _ := ContinuousMap.ext (specialPart_inclusion i)
  refine ⟨fun x y => ?_⟩
  have hz := (unitary_degree_two_vanishes n hn M).elim (pull r M 2 x) (pull r M 2 y)
  have hx := pull_comp (suInclusion n) r M 2 x
  have hy := pull_comp (suInclusion n) r M 2 y
  rw [comp] at hx hy
  simpa [pull] using hx.trans ((congrArg (pull (suInclusion n) M 2) hz).trans hy.symm)

end TopComb.Geometry
