module

public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Homogeneous spaces of σ-compact groups, and the upper half plane

T. tom Dieck, *Transformation Groups*, I(2.13). Let a σ-compact topological group `G` act
continuously and transitively on a Hausdorff Baire space `X` (for instance a locally compact one),
and let `H` be the isotropy group of `x`. Then `g H ↦ g x` is an isomorphism of `G`-spaces
`G/H ≅ X` (`TopComb.homogeneousSpaceEquivariantHomeomorphOfSigmaCompact`): the orbit map is open by
the open mapping theorem for group actions.

As an example, the action of `SL(2, ℝ)` on the upper half plane `ℍ` by Möbius transformations gives
`ℍ ≅ SL(2, ℝ)/SO(2)` (`TopComb.upperHalfPlaneEquivariantHomeomorph`).
-/

@[expose] public section

noncomputable section

open MulAction Topology
open scoped MatrixGroups

namespace TopComb

section General

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SigmaCompactSpace G]
  [TopologicalSpace X] [T2Space X] [BaireSpace X] [MulAction G X] [ContinuousSMul G X]
  [IsPretransitive G X]

/-- Let a σ-compact group `G` act continuously and transitively on the Hausdorff Baire space `X`,
and let `H` be the isotropy group of `x`. Then `g H ↦ g x` is an isomorphism of `G`-spaces
`G/H ≅ X`. -/
def homogeneousSpaceEquivariantHomeomorphOfSigmaCompact (x : X) (H : Subgroup G)
    (hH : stabilizer G x = H) : EquivariantHomeomorph G (G ⧸ H) X := by
  subst hH
  refine ⟨(Equiv.ofBijective (ofQuotientStabilizer G x)
    ⟨injective_ofQuotientStabilizer G x, fun y => ?_⟩).toHomeomorphOfContinuousOpen ?_ ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    exact ⟨(g : G ⧸ stabilizer G x), rfl⟩
  · exact (continuous_id.smul continuous_const).quotient_lift _
  · intro U hU
    have h := isOpenMap_smul_of_sigmaCompact (G := G) x _
      (hU.preimage (QuotientGroup.continuous_mk (N := stabilizer G x)))
    convert h using 1
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, hq, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨(g : G ⧸ stabilizer G x), hg, rfl⟩
  · intro g q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    exact mul_smul g h x

/-- The isomorphism `G/H ≅ X` sends `g H` to `g x`. -/
@[simp]
theorem homogeneousSpaceEquivariantHomeomorphOfSigmaCompact_mk (x : X) (H : Subgroup G)
    (hH : stabilizer G x = H) (g : G) :
    homogeneousSpaceEquivariantHomeomorphOfSigmaCompact x H hH (g : G ⧸ H) = g • x := by
  subst hH
  rfl

end General

section UpperHalfPlane

/-- The rotation group `SO(2)` as a subgroup of `SL(2, ℝ)`. -/
def specialOrthogonalSubgroupTwo : Subgroup SL(2, ℝ) where
  carrier := {A | A.1 ∈ Matrix.orthogonalGroup (Fin 2) ℝ}
  mul_mem' {A B} hA hB := by
    change A.1 * B.1 ∈ Matrix.orthogonalGroup (Fin 2) ℝ
    exact mul_mem hA hB
  one_mem' := one_mem (Matrix.orthogonalGroup (Fin 2) ℝ)
  inv_mem' {A} hA := by
    have h1 : star A.1 * A.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 hA
    have h2 : A.1 * (A⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
    have h3 : (A⁻¹).1 = star A.1 := by
      rw [← Matrix.one_mul (A⁻¹).1, ← h1, Matrix.mul_assoc, h2, Matrix.mul_one]
    change (A⁻¹).1 ∈ Matrix.orthogonalGroup (Fin 2) ℝ
    rw [h3]
    exact Unitary.star_mem hA

/-- A matrix in `SL(2, ℝ)` lies in the rotation group exactly if it is a special orthogonal matrix.
-/
theorem mem_specialOrthogonalSubgroupTwo_iff {A : SL(2, ℝ)} :
    A ∈ specialOrthogonalSubgroupTwo ↔ A.1 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨fun h => Matrix.mem_specialOrthogonalGroup_iff.2 ⟨h, A.2⟩,
    fun h => (Matrix.mem_specialOrthogonalGroup_iff.1 h).1⟩

/-- The isotropy group of `i ∈ ℍ` in `SL(2, ℝ)` is `SO(2)`. -/
theorem stabilizer_upperHalfPlane_I :
    stabilizer SL(2, ℝ) UpperHalfPlane.I = specialOrthogonalSubgroupTwo := by
  ext A
  rw [mem_stabilizer_iff, mem_specialOrthogonalSubgroupTwo_iff,
    Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  constructor
  · intro h
    obtain ⟨h0, h1⟩ := (Matrix.SpecialLinearGroup.smul_I_eq_I_iff A).1 h
    exact ⟨h0.symm, by linarith, Matrix.SpecialLinearGroup.sq_add_sq_eq_one_of_smul_I_eq_I h⟩
  · rintro ⟨h0, h1, -⟩
    exact (Matrix.SpecialLinearGroup.smul_I_eq_I_iff A).2 ⟨h0.symm, by linarith⟩

/-- **The upper half plane as a homogeneous space** (tom Dieck, *Transformation Groups*, I(2.13)):
the action of `SL(2, ℝ)` on `ℍ` by Möbius transformations gives the isomorphism of
`SL(2, ℝ)`-spaces `SL(2, ℝ)/SO(2) ≅ ℍ`, `A SO(2) ↦ A i`. -/
def upperHalfPlaneEquivariantHomeomorph :
    EquivariantHomeomorph SL(2, ℝ) (SL(2, ℝ) ⧸ specialOrthogonalSubgroupTwo) UpperHalfPlane :=
  homogeneousSpaceEquivariantHomeomorphOfSigmaCompact UpperHalfPlane.I _ stabilizer_upperHalfPlane_I

/-- The isomorphism `SL(2, ℝ)/SO(2) ≅ ℍ` sends the coset of `A` to `A i`. -/
theorem upperHalfPlaneEquivariantHomeomorph_mk (A : SL(2, ℝ)) :
    upperHalfPlaneEquivariantHomeomorph (A : SL(2, ℝ) ⧸ specialOrthogonalSubgroupTwo) =
      A • UpperHalfPlane.I :=
  homogeneousSpaceEquivariantHomeomorphOfSigmaCompact_mk _ _ _ A

end UpperHalfPlane

end TopComb
