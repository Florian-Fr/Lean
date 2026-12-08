module

public import TopologicalFLM.ChernSuspension
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.Topology.Algebra.Quaternion.Unitary
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Circle

/-! Splitting the determinant at one diagonal entry identifies `U(n)` with
`S¹ × SU(n)` as spaces. In rank two this computes the vertex estimates directly
from the sphere and sphere-product theorems. -/

public section
noncomputable section

namespace TopologicalFLM.Geometry

open TauCeti Matrix.UnitaryGroup ContinuousMap Postnikov
open scoped Quaternion

/-- The diagonal section of the determinant in coordinate `i`. -/
def unitaryDetSection {n : ℕ} (i : Fin n) : C(Circle, Unitary n) :=
  ⟨fun z => unitaryTorusHom _ (fun j => if j = i then z else 1),
    continuous_unitaryTorusHom.comp (continuous_pi fun j => by
      by_cases h : j = i
      · simp only [ite_eq_left h]
        exact continuous_id
      · simpa only [ite_eq_right h] using (continuous_const : Continuous fun _ : Circle => (1 : Circle)))⟩

@[simp] theorem det_section {n : ℕ} (i : Fin n) (z : Circle) :
    detCircle (unitaryDetSection i z) = z := by
  apply Circle.ext
  rw [coe_detCircle]
  change (unitaryTorusHom (Fin n) _ : Matrix (Fin n) (Fin n) ℂ).det = _
  rw [coe_unitaryTorusHom, Matrix.det_diagonal, Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

private theorem section_one {n : ℕ} (i : Fin n) : unitaryDetSection i 1 = 1 := by
  change unitaryTorusHom _ _ = 1
  simp only [ite_self]
  exact (congrArg (unitaryTorusHom (Fin n)) (show (fun _ : Fin n => (1 : Circle)) = 1 from funext fun _ => rfl)).trans (map_one _)

@[simp] theorem det_suInclusion (n : ℕ) (s : SU n) : detCircle (suInclusion n s) = 1 := by
  apply Circle.ext
  rw [coe_detCircle]
  exact (Matrix.mem_specialUnitaryGroup_iff.mp s.property).2

/-- Removing one diagonal determinant factor gives a continuous retraction onto `SU(n)`. -/
def specialUnitaryRetraction {n : ℕ} (i : Fin n) : C(Unitary n, SU n) := by
  let f : C(Unitary n, Unitary n) := ⟨fun g => (unitaryDetSection i (detCircle g))⁻¹ * g,
    (unitaryDetSection i).continuous.comp continuous_detCircle |>.inv.mul continuous_id⟩
  have h (g : Unitary n) : detCircle (f g) = 1 := by
    change detCircle ((unitaryDetSection i (detCircle g))⁻¹ * g) = 1
    simp
  refine ⟨fun g => ⟨(f g).val, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨(f g).property, ?_⟩⟩,
    (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
  simpa only [coe_detCircle, Circle.coe_one] using congrArg (fun z : Circle => (z : ℂ)) (h g)

theorem inclusion_specialPart {n : ℕ} (i : Fin n) (g : Unitary n) :
    suInclusion n (specialUnitaryRetraction i g) = (unitaryDetSection i (detCircle g))⁻¹ * g := by
  apply Subtype.ext
  rfl

@[simp] theorem specialPart_inclusion {n : ℕ} (i : Fin n) (s : SU n) :
    specialUnitaryRetraction i (suInclusion n s) = s := by
  apply Subtype.ext
  exact congrArg (fun A : Unitary n => A.val) (show suInclusion n (specialUnitaryRetraction i (suInclusion n s)) =
    suInclusion n s by rw [inclusion_specialPart, det_suInclusion, section_one, inv_one, one_mul])

/-- The determinant splitting as a homeomorphism in every positive rank. -/
def unitaryDetHomeomorph {n : ℕ} (i : Fin n) : Unitary n ≃ₜ Circle × SU n where
  toFun g := (detCircle g, specialUnitaryRetraction i g)
  invFun t := unitaryDetSection i t.1 * suInclusion n t.2
  left_inv g := by
    change unitaryDetSection i (detCircle g) * suInclusion n (specialUnitaryRetraction i g) = g
    rw [inclusion_specialPart, mul_inv_cancel_left]
  right_inv t := by
    obtain ⟨z, s⟩ := t
    have h : detCircle (unitaryDetSection i z * suInclusion n s) = z := by simp
    apply Prod.ext h
    apply Subtype.ext
    exact congrArg (fun A : Unitary n => A.val) (show suInclusion n (specialUnitaryRetraction i
      (unitaryDetSection i z * suInclusion n s)) = suInclusion n s by
        rw [inclusion_specialPart, h, inv_mul_cancel_left])
  continuous_toFun := continuous_detCircle.prodMk (specialUnitaryRetraction i).continuous
  continuous_invFun := ((unitaryDetSection i).continuous.comp continuous_fst).mul
    ((suInclusion n).continuous.comp continuous_snd)

@[simp] theorem unitaryDetHomeomorph_snd {n : ℕ} (i : Fin n) (g : Unitary n) :
    (unitaryDetHomeomorph i g).2 = specialUnitaryRetraction i g := by rfl

/-- Wu generators for `SU(n)` pull back to Wu generators on `U(n)` in indices `j ≥ 2`. -/
theorem unitary_of_special_unitary_wu {n : ℕ} (i : Fin n) (t : Wu (SU n) n) :
    Nonempty (Wu (Unitary n) n) := by
  apply pull_wu t (specialUnitaryRetraction i)
  intro j hj hn hz
  have h := pull_comp (suInclusion n) (specialUnitaryRetraction i) _ _ (t.x j)
  rw [hz, map_zero] at h
  rw [show (specialUnitaryRetraction i).comp (suInclusion n) = ContinuousMap.id _ from
    ContinuousMap.ext (specialPart_inclusion i)] at h
  exact t.nonzero j hj hn (by simpa [pull] using h)

/-- The homeomorphism from `SU(2)` to the Euclidean unit 3-sphere through unit quaternions. -/
def specialUnitaryTwoSphere : SU 2 ≃ₜ Examples.Sphere 3 :=
  Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm.toHomeomorph.trans
    (Quaternion.unitaryHomeomorphSphere.trans
      (sphereHomeomorphOfFinrankEq (by simp [Quaternion.finrank_eq_four])))

/-- The dimension-three estimate for a finite simplicial homotopy model of `SU(2)`. -/
theorem special_unitary_two_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (e : HomotopyEquiv K.Realization (SU 2)) : Estimates 3 3 (Fintype.card V) := by
  let f : SU 2 ≃ₜ TopCat.sphere.{0} 3 := specialUnitaryTwoSphere.trans Homeomorph.ulift.symm
  exact sphere_product K [3] (by decide) (by simp) (e.trans f.toHomotopyEquiv)

/-- The sphere factors of `U(2)` give a degree-four product generated in degrees at most three. -/
theorem unitary_two_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (e : HomotopyEquiv K.Realization (Unitary 2)) : Estimates 3 4 (Fintype.card V) := by
  let f : Circle ≃ₜ TopCat.sphere.{0} 1 :=
    EuclideanSpace.sphereHomeomorphCircle.symm.trans Homeomorph.ulift.symm
  let g : SU 2 ≃ₜ TopCat.sphere.{0} 3 := specialUnitaryTwoSphere.trans Homeomorph.ulift.symm
  let h := (unitaryDetHomeomorph (0 : Fin 2)).trans (f.prodCongr g)
  exact sphere_product K [1, 3] (by decide) (by simp) (e.trans h.toHomotopyEquiv)

end TopologicalFLM.Geometry
