module

public import TopComb.Index.OrbitCover
public import TopComb.Cohomology.Powers
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Covering
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SimplyConnected
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.ReflectionPair
public import TauCeti.Topology.Algebra.QuadraticForm.RealSpecialOrthogonal
public import TopComb.Index.Antipodal
public import TopComb.Index.DoubleCover
public import TopComb.Index.Sphere

public section

/-!
# Spheres in Spin groups

Multiplication by a fixed unit vector in the Clifford algebra gives an
equivariant sphere in the compact Spin group. Its projection is the product
of the corresponding two reflections in the special orthogonal group.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/SpinVertices.lean`
(general part).
-/

noncomputable section

namespace TopComb.Geometry

open TauCeti Examples
open _root_.CliffordAlgebra

/-- The central scalar `-1` in the compact Spin group. -/
abbrev spinSign (n : ℕ) [NeZero n] :=
  _root_.CliffordAlgebra.spinGroup.negOne (realCliffordForm n 0) (nondegenerate_realCliffordForm n 0).ne_zero

/-- The central involution of `Spin(d+1)` has coindex at least `d`. -/
theorem spin_reflection_coindex (d : ℕ) :
    CoindexGE (fun g : realCliffordSpinGroupZero (d+1) => spinSign (d+1) * g) d := by
  let e := EuclideanSpace.equiv (Fin (d+1)) ℝ
  let b : Sphere d := (sphere_nonempty d).some
  let f (x : Sphere d) := spinReflectionPair (realCliffordForm (d+1) 0)
    (e x) (e b) (realCliffordForm_zero_euclideanSpaceEquiv_eq_one x)
    (realCliffordForm_zero_euclideanSpaceEquiv_eq_one b)
  refine ⟨⟨f, continuous_spinReflectionPair _ _ _ _ (e.continuous.comp continuous_subtype_val)
    continuous_const⟩, ?_⟩
  intro x
  apply Subtype.ext
  change (f (-x)).val = (spinSign (d+1) * f x).val
  simp [f, spinSign, coe_spinReflectionPair, coe_neg_sphere, _root_.CliffordAlgebra.spinGroup.coe_negOne]

/-- The compact Spin projection in matrix coordinates. -/
def spinProj (n : ℕ) [NeZero n] : realCliffordSpinGroupZero n →ₜ* SO n :=
  let e := (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm n).symm
  ⟨e.toMulEquiv.toMonoidHom.comp (realCliffordSpinDoubleCoverZero n).rightHom,
    e.continuous.comp (continuous_realCliffordSpinDoubleCoverZero_rightHom n)⟩

/-- The nonidentity deck transformation of the compact Spin cover. -/
@[expose] def spinFlip (n : ℕ) [NeZero n] : C(realCliffordSpinGroupZero n, realCliffordSpinGroupZero n) :=
  ⟨fun x => spinSign n * x, continuous_const.mul continuous_id⟩

theorem spinFlip_involutive (n : ℕ) [NeZero n] : Function.Involutive (spinFlip n) :=
  fun x => (mul_assoc _ _ _).symm.trans (by rw [_root_.CliffordAlgebra.spinGroup.negOne_mul_self, one_mul])

/-- The two integer units act by the identity and the central sign in Spin(n). -/
abbrev spinSigns (n : ℕ) [NeZero n] : MulAction ℤˣ (realCliffordSpinGroupZero n) :=
  OrbitCover.signs (spinFlip n) (spinFlip_involutive n)

/-- The compact Spin projection is the principal double cover of matrix SO(n). -/
theorem spin_principal (n : ℕ) [NeZero n] :
    letI := spinSigns n
    IsQuotientCoveringMap (spinProj n).toContinuousMap ℤˣ := by
  let := spinSigns n
  let Q := realCliffordForm n 0
  let S := realCliffordSpinDoubleCoverZero n
  let e := (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm n).symm
  apply principal_of_involution _ (spinFlip n) (spinFlip_involutive n)
  · intro x hx
    change spinSign n * x = x at hx
    exact _root_.CliffordAlgebra.spinGroup.negOne_ne_one Q _ (mul_right_cancel
      (show spinSign n * x = 1 * x by simpa only [one_mul] using hx))
  · exact e.surjective.comp S.rightHom_surjective
  · intro x y
    change e (S.rightHom x) = e (S.rightHom y) ↔ x = y ∨ x = spinSign n * y
    rw [e.injective.eq_iff, show S.rightHom = spinToSpecialOrthogonal Q from realCliffordSpinDoubleCoverZero_rightHom n]
    refine ⟨eq_or_eq_negOne_mul_of_spinToSpecialOrthogonal_eq Q (nondegenerate_realCliffordForm n 0) x y, ?_⟩
    rintro (rfl | rfl)
    · rfl
    · rw [map_mul, show spinToSpecialOrthogonal Q (spinSign n) = 1 from
        _root_.CliffordAlgebra.spinGroup.negOne_mem_ker_spinToSpecialOrthogonal Q _, one_mul]

end TopComb.Geometry
