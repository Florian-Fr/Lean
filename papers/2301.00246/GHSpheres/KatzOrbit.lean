module

public import GHSpheres.KatzSymmetry
public import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup

public section

/-!
# The rotation quotient of the regular tetrahedron

In Remark 5.7 of arXiv:2301.00246, an orthogonal frame modulo all permutations of
the four vertices is the same as a rotation modulo the even permutations. Every
orbit contains an orientation-preserving frame, since exchanging two vertices
reverses orientation. The induced continuous bijection is a homeomorphism by
compactness.
-/

noncomputable section
namespace GHSpheres.Katz.Gram

open Matrix

local notation "O₃" => orthogonalGroup (Fin 3) ℝ
local notation "SO₃" => specialOrthogonalGroup (Fin 3) ℝ

/-- Orthogonal frames up to permutation of the reference tetrahedron. -/
abbrev regularOrbit := O₃ ⧸ symmetries.range

/-- The space `SO(3)/A₄` of tetrahedra obtained from one by rotations. -/
abbrev rotationOrbit := SO₃ ⧸ rotations.range

private def incl : SO₃ →* O₃ where
  toFun M := ⟨M.val, (mem_specialOrthogonalGroup_iff.mp M.property).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem incl_range (M : SO₃) : incl M ∈ symmetries.range ↔ M ∈ rotations.range := by
  constructor
  · rintro ⟨e, he⟩
    have h : (symmetries e).val = M.val := congrArg (fun Q : O₃ => Q.val) he
    have hs : e ∈ alternatingGroup (Fin 4) := by
      have hd := symmetries_det e
      rw [h, (mem_specialOrthogonalGroup_iff.mp M.property).2] at hd
      rw [Equiv.Perm.mem_alternatingGroup]
      rcases Int.units_eq_one_or (Equiv.Perm.sign e) with he | he
      · exact he
      · norm_num [he] at hd
    refine ⟨⟨e, hs⟩, Subtype.ext ?_⟩
    exact (rotations_val _).trans h
  · rintro ⟨e, rfl⟩
    exact ⟨e.val, Subtype.ext (rotations_val e).symm⟩

private def toRegular : rotationOrbit → regularOrbit :=
  Quotient.lift (s := QuotientGroup.leftRel rotations.range)
    (fun M => (QuotientGroup.mk (incl M) : regularOrbit)) fun A B h => by
      rw [QuotientGroup.eq, ← map_inv, ← map_mul, incl_range]
      exact QuotientGroup.leftRel_apply.mp h

private theorem toRegular_continuous : Continuous toRegular := by
  rw [(QuotientGroup.isQuotientMap_mk rotations.range).continuous_iff]
  have h : Continuous incl := continuous_subtype_val.subtype_mk _
  exact QuotientGroup.continuous_mk.comp h

private theorem toRegular_injective : Function.Injective toRegular := by
  intro a b
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective b
  change (QuotientGroup.mk (incl A) : regularOrbit) = QuotientGroup.mk (incl B) → _
  rw [QuotientGroup.eq, ← map_inv, ← map_mul, incl_range, QuotientGroup.eq]
  exact id

private theorem adjust (A : O₃) :
    ∃ B : O₃, B.val.det = 1 ∧ (QuotientGroup.mk B : regularOrbit) = QuotientGroup.mk A := by
  have h : A.val.det ^ 2 = 1 := by
    have hh := congrArg det ((mem_orthogonalGroup_iff _ _).mp A.property)
    rwa [det_mul, det_transpose, ← pow_two, det_one] at hh
  rcases sq_eq_one_iff.mp h with he | he
  · exact ⟨A, he, rfl⟩
  let e := Equiv.swap (0 : Fin 4) 1
  refine ⟨A * symmetries e, ?_, QuotientGroup.mk_mul_of_mem _ ⟨e, rfl⟩⟩
  rw [Submonoid.coe_mul, det_mul, he, symmetries_det,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
  norm_num

private theorem toRegular_surjective : Function.Surjective toRegular := by
  intro a
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨B, hB, he⟩ := adjust A
  let C : SO₃ := ⟨B.val, mem_specialOrthogonalGroup_iff.mpr ⟨B.property, hB⟩⟩
  exact ⟨QuotientGroup.mk C, he⟩

private theorem regular_t2 : T2Space regularOrbit := by
  have : IsClosed (symmetries.range : Set O₃) := by
    rw [MonoidHom.coe_range]
    exact (Set.finite_range symmetries).isClosed
  infer_instance

/-- The orbit space of the full tetrahedral action is homeomorphic to `SO(3)/A₄`. -/
def regularOrbitHomeomorph : regularOrbit ≃ₜ rotationOrbit := by
  letI := regular_t2
  let e : rotationOrbit ≃ regularOrbit :=
    Equiv.ofBijective toRegular ⟨toRegular_injective, toRegular_surjective⟩
  exact (Continuous.homeoOfEquivCompactToT2 (f := e) toRegular_continuous).symm

end GHSpheres.Katz.Gram
