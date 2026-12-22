module

public import GHSpheres.KatzOrbit
public import GHSpheres.KatzPolar

@[expose] public section

/-!
# The homotopy type of unordered weighted tetrahedra

For Remark 5.7 of arXiv:2301.00246, the polar deformation commutes with every
symmetry of the reference tetrahedron. It descends through the quotient by
permutations to a deformation retraction onto the regular orbit. That orbit
is homeomorphic to the rotation quotient `SO(3)/A₄`.
-/

noncomputable section
namespace GHSpheres.Katz.Gram

open Matrix
open scoped ContinuousMap unitInterval

local notation "O₃" => orthogonalGroup (Fin 3) ℝ

/-- Two weighted configurations agree after relabeling the four vertices. -/
def weightedRel (q : ℝ) : Setoid (Weighted q) where
  r M N := ∃ e, M.val * (symmetries e).val = N.val
  iseqv := by
    constructor
    · intro M
      exact ⟨1, by rw [map_one, Submonoid.coe_one, Matrix.mul_one]⟩
    · rintro M N ⟨e, he⟩
      refine ⟨e⁻¹, ?_⟩
      rw [← he, Matrix.mul_assoc, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one,
        Submonoid.coe_one, Matrix.mul_one]
    · rintro M N P ⟨e, he⟩ ⟨f, hf⟩
      exact ⟨e * f, by rw [map_mul, Submonoid.coe_mul, ← Matrix.mul_assoc, he, hf]⟩

/-- Weighted tetrahedra up to permutation of their vertices. -/
abbrev weightedOrbit (q : ℝ) := Quotient (weightedRel q)

/-- Forget the ordering of a weighted tetrahedron. -/
def weightedMk (q : ℝ) (M : Weighted q) : weightedOrbit q := Quotient.mk _ M

theorem isQuotientMap_weightedMk (q : ℝ) : Topology.IsQuotientMap (weightedMk q) :=
  isQuotientMap_quotient_mk'

variable {q : ℝ}

theorem weightedMk_eq (M N : Weighted q) :
    weightedMk q M = weightedMk q N ↔ ∃ e, M.val * (symmetries e).val = N.val :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Polar retraction modulo tetrahedral symmetry. -/
def quotientPolar (q : ℝ) : C(weightedOrbit q, regularOrbit) where
  toFun := Quotient.lift (s := weightedRel q)
    (fun M => (QuotientGroup.mk (polarMap q M) : regularOrbit)) (by
      rintro M N ⟨e, he⟩
      have h : polarMap q N = polarMap q M * symmetries e := by
        apply Subtype.ext
        change polar N.val = polar M.val * (symmetries e).val
        rw [← he, polar_mul_orthogonal]
      rw [h]
      exact (QuotientGroup.mk_mul_of_mem (s := symmetries.range) (polarMap q M)
        (b := symmetries e) ⟨e, rfl⟩).symm)
  continuous_toFun := (isQuotientMap_weightedMk q).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp (polarMap q).continuous)

variable (hq : 1 / 3 < q)

/-- Regular unordered tetrahedra as weighted configurations. -/
def quotientRegular : C(regularOrbit, weightedOrbit q) where
  toFun := Quotient.lift (s := QuotientGroup.leftRel symmetries.range)
    (fun A => weightedMk q (regularMap hq A)) (by
      rintro A B h
      obtain ⟨e, he⟩ := MonoidHom.mem_range.mp (QuotientGroup.leftRel_apply.mp h)
      have hb : B = A * symmetries e := inv_mul_eq_iff_eq_mul.mp he.symm
      rw [hb]
      exact (weightedMk_eq _ _).mpr ⟨e, rfl⟩)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk symmetries.range).continuous_iff.mpr
    ((isQuotientMap_weightedMk q).continuous.comp (regularMap hq).continuous)

/-- The polar deformation respects the orbit relation at all times. -/
def quotientDeformation : C(I × weightedOrbit q, weightedOrbit q) where
  toFun z := Quotient.lift (s := weightedRel q)
    (fun M => weightedMk q (deformation hq (z.1, M))) (by
      rintro M N ⟨e, he⟩
      apply (weightedMk_eq _ _).mpr
      refine ⟨e, ?_⟩
      change deform z.1 M.val * (symmetries e).val = deform z.1 N.val
      rw [← he, deform_mul_orthogonal _ _ _ z.1.property]) z.2
  continuous_toFun := (isQuotientMap_weightedMk q).continuous_lift_prod_right
    ((isQuotientMap_weightedMk q).continuous.comp (deformation hq).continuous)

theorem quotientDeformation_start (x : weightedOrbit q) :
    quotientDeformation hq (0, x) = x := by
  obtain ⟨M, rfl⟩ := (isQuotientMap_weightedMk q).surjective x
  exact congrArg (weightedMk q) (deform_start hq M)

theorem quotientDeformation_end (x : weightedOrbit q) :
    quotientDeformation hq (1, x) = quotientRegular hq (quotientPolar q x) := by
  obtain ⟨M, rfl⟩ := (isQuotientMap_weightedMk q).surjective x
  exact congrArg (weightedMk q) (deform_end hq M)

theorem quotientDeformation_fixed (t : I) (x : regularOrbit) :
    quotientDeformation hq (t, quotientRegular hq x) = quotientRegular hq x := by
  obtain ⟨Q, rfl⟩ := QuotientGroup.mk_surjective x
  exact congrArg (weightedMk q) (deform_fixed hq t Q)

theorem quotientPolar_regular (x : regularOrbit) :
    quotientPolar q (quotientRegular hq x) = x := by
  obtain ⟨Q, rfl⟩ := QuotientGroup.mk_surjective x
  exact congrArg (QuotientGroup.mk (s := symmetries.range)) (polar_regular hq Q)

/-- The regular configurations are a strong deformation retract in the quotient. -/
def orbitEquiv : weightedOrbit q ≃ₕ regularOrbit where
  toFun := quotientPolar q
  invFun := quotientRegular hq
  left_inv := ContinuousMap.Homotopic.symm
    ⟨⟨quotientDeformation hq, quotientDeformation_start hq, quotientDeformation_end hq⟩⟩
  right_inv := by
    rw [show (quotientPolar q).comp (quotientRegular hq) = ContinuousMap.id _ from
      ContinuousMap.ext (quotientPolar_regular hq)]

/-- For `q > 1/3`, the unordered configuration space has the homotopy type of
`SO(3)/A₄`, the rotation factor in Remark 5.7. -/
def weightedOrbitEquiv : weightedOrbit q ≃ₕ rotationOrbit :=
  (orbitEquiv hq).trans regularOrbitHomeomorph.toHomotopyEquiv

end GHSpheres.Katz.Gram
