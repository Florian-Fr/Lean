module

public import TopComb.Cohomology.LieGroups.LineRotationSphere
public import TauCeti.Analysis.Matrix.EuclideanLin
import all TopComb.Cohomology.LieGroups.LineRotation
import Mathlib.Topology.LocalAtTarget
public import TopComb.Cohomology.LieGroups.LineRotation
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Projective.LineProjection

public section

/-!
# Orbits of line rotations

The orbit of a fixed unit vector under the Bott family is a continuous
map onto the unit sphere. Off the original vector it is a homeomorphism.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/LineRotationOrbit.lean`.
-/

noncomputable section
namespace TopComb.Geometry.LineRotation
open Matrix Metric Set Topology ContinuousMap
variable {n : ℕ}

abbrev UnitSphere (n : ℕ) := sphere (0 : ComplexEuclidean n) 1

/-- Evaluate a unitary matrix at a unit vector. -/
def evaluation (x : UnitSphere n) : C(Unitary n,UnitSphere n) where
  toFun A := ⟨UnitaryGroup.toLinearIsometryEquiv A x,mem_sphere_zero_iff_norm.mpr <|
    ((UnitaryGroup.toLinearIsometryEquiv A).norm_map _).trans (mem_sphere_zero_iff_norm.mp x.property)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    simp only [UnitaryGroup.toLinearIsometryEquiv_apply]
    fun_prop

/-- The sphere map obtained by evaluating the Bott family. -/
def orbit (x : UnitSphere n) := (evaluation x).comp (bott n)

theorem orbit_apply (x : UnitSphere n) (w : Circle × ComplexLines n) :
    (orbit x w : ComplexEuclidean n) = operator w.1 w.2 x := by
  change UnitaryGroup.toLinearIsometryEquiv (rotation w.1 w.2) x = _
  rw [UnitaryGroup.toLinearIsometryEquiv_apply,←Matrix.toEuclideanCLM_toLp]
  exact congrArg (fun T : End n => T x) ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).apply_symm_apply _)

theorem unique_orbit (x y : UnitSphere n) (hy : y≠x) : ∃! w, orbit x w=y := by
  obtain ⟨w,hw,hu⟩ := unique_line_rotation x.val y.val
    ((mem_sphere_zero_iff_norm.mp y.property).trans (mem_sphere_zero_iff_norm.mp x.property).symm)
    (fun h => hy (Subtype.ext h))
  exact ⟨w,Subtype.ext ((orbit_apply x w).trans hw),fun v hv => hu v ((orbit_apply x v).symm.trans (congrArg Subtype.val hv))⟩

/-- On the complement of the basepoint fiber, sphere evaluation is a homeomorphism. -/
def orbitPunctured (x : UnitSphere n) : ((orbit x) ⁻¹' ({x}ᶜ : Set (UnitSphere n))) ≃ₜ ({x}ᶜ : Set (UnitSphere n)) := by
  let T : Set (UnitSphere n) := {x}ᶜ
  let f := T.restrictPreimage (orbit x)
  have bij : Function.Bijective f := by
    constructor
    · intro u v eq
      apply Subtype.ext
      have hu : orbit x u.val ≠ x := u.property
      have hv : orbit x v.val = orbit x u.val := (congrArg Subtype.val eq).symm
      exact (unique_orbit _ _ hu).unique rfl hv
    · intro y
      obtain ⟨w,hw,_⟩ := unique_orbit x y.val y.property
      exact ⟨⟨w,show orbit x w ∈ T by rw [hw]; exact y.property⟩,Subtype.ext hw⟩
  exact (Equiv.ofBijective f bij).toHomeomorphOfContinuousClosed
    (orbit x).continuous.restrictPreimage ((orbit x).continuous.isClosedMap.restrictPreimage T)

theorem orbit_regular (x : UnitSphere n) :
    IsOpenEmbedding (((orbit x) ⁻¹' ({x}ᶜ : Set (UnitSphere n))).domRestrict (orbit x)) :=
  (isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal).comp (orbitPunctured x).isOpenEmbedding

end TopComb.Geometry.LineRotation
