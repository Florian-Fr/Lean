module

public import MetricReconstruction.DiskJoin
public import MetricReconstruction.Theorem54
public import Mathlib.Topology.Category.TopCat.Limits.Basic

@[expose] public section

/-!
# The circle attachment in Remark 5.5

The projection of the boundary torus to its boundary-circle factor attaches a solid torus
to a circle. The resulting pushout is homeomorphic to the join of two circles.
-/

noncomputable section

open TopComb TopComb.Discontinuity CategoryTheory CategoryTheory.Limits
open scoped ContinuousMap

namespace MetricReconstruction

/-- The solid-torus attachment along the projection of its boundary onto the first circle. -/
def circleProjectionAttachment : TopCat :=
  pushout
    (TopCat.ofHom (sphereProdToBall
      (E := EuclideanSpace ℝ (Fin 2)) (M := Examples.Sphere 1)))
    (TopCat.ofHom
      (ContinuousMap.fst : C(AngSphere (EuclideanSpace ℝ (Fin 2)) × Examples.Sphere 1,
        AngSphere (EuclideanSpace ℝ (Fin 2)))))

/-- The projection attachment of Remark 5.5 is homeomorphic to the join of two circles. -/
def circleProjectionAttachmentHomeomorph :
    circleProjectionAttachment ≃ₜ QuotientJoin (Examples.Sphere 1) (Examples.Sphere 1) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have m₀ : Examples.Sphere 1 :=
    ⟨EuclideanSpace.single 0 1, Metric.mem_sphere.mpr (by simp)⟩
  have : Nonempty (Examples.Sphere 1) := ⟨m₀⟩
  have : Nonempty (AngSphere E) := ⟨AngSphere.ofSphere m₀⟩
  let e := TopCat.homeoOfIso ((isPushout_diskJoin (E := E) m₀).isoPushout)
  exact e.symm.trans (QuotientJoin.congr (AngSphere.homeomorph (E := E)) (Homeomorph.refl _))

/-- The projection attachment of a solid torus in Remark 5.5 is a model for the critical
geodesic Vietoris–Rips metric thickening of the circle. -/
theorem remark_5_5_circleProjectionAttachment :
    Nonempty (ComplexThickening (vietorisRipsLe
      (AngSphere (EuclideanSpace ℝ (Fin 2))) (2 * Real.pi / 3)) ≃ₕ
      circleProjectionAttachment) := by
  obtain ⟨e⟩ := theorem_5_4_circle (E := EuclideanSpace ℝ (Fin 2)) (by simp)
  let e' := (QuotientJoin.sphereHomeomorph 1 1).symm.trans
    circleProjectionAttachmentHomeomorph.symm
  exact ⟨e.trans e'.toHomotopyEquiv⟩

end MetricReconstruction
