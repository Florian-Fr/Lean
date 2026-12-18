module

public import MetricReconstruction.OrdinaryRipsCircleHomology
public import MetricReconstruction.Theorem54
public import Mathlib.Analysis.Real.Cardinality
import TopComb.Rips.Hausmann

public section

/-!
# Wedge recognition at the critical circle scale

The critical ordinary Rips realization is a simply connected space of CW type
with positive integral homology concentrated in degree two. Free Moore space
recognition identifies its homotopy type from a basis of that group.
-/

noncomputable section

open AbstractSimplicialComplex TauCeti TopComb
open scoped ContinuousMap

namespace MetricReconstruction

/-- A basis of the second integral homology indexed by the open phase interval
identifies the critical ordinary circle Rips realization with the wedge of
two-spheres indexed by that interval. -/
theorem nonempty_homotopyEquiv_criticalCircleRips_sphereWedge_of_homology
    (e : ((singularChains ℤ).obj (TopCat.of (Realization criticalCircleRipsComplex))).homology 2
      ≃ₗ[ℤ] (Set.Ioo (0 : ℝ) circleRipsCriticalScale →₀ ℤ)) :
    Nonempty ((Realization criticalCircleRipsComplex) ≃ₕ
      TopCat.sphereWedge (fun _ : Set.Ioo (0 : ℝ) circleRipsCriticalScale => 2)) := by
  let : SimplyConnectedSpace (Realization criticalCircleRipsComplex) :=
    simplyConnectedSpace_criticalCircleRips
  let : CWType (Realization criticalCircleRipsComplex) := cwType_realization _
  exact TopCat.nonempty_homotopyEquiv_sphereWedge_of_homologyEquiv (le_refl 2)
    (fun k hk hk₂ => isZero_criticalCircleRipsHomology k (by omega) hk₂) e

/-- The open phase interval contains continuum many points. -/
theorem criticalCirclePhase_card :
    Cardinal.mk (Set.Ioo (0 : ℝ) circleRipsCriticalScale) = Cardinal.continuum :=
  Cardinal.mk_Ioo_real circleRipsCriticalScale_pos

/-- **Example C.3** of arXiv:1706.04876. At one third of the circumference, the ordinary
closed Rips complex of the circle is homotopy equivalent to a wedge of continuum many
two-spheres. -/
theorem exampleC3OrdinaryRipsHomotopyEquiv :
    Nonempty ((Realization criticalCircleRipsComplex) ≃ₕ
      TopCat.sphereWedge (fun _ : ℝ => 2)) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_criticalCircleRips_sphereWedge_of_homology
    criticalCircleRipsSecondHomologyLinearEquiv
  obtain ⟨q⟩ := Cardinal.eq.mp (criticalCirclePhase_card.trans Cardinal.mk_real.symm)
  exact ⟨e.trans (TopCat.sphereWedgeIndexHomeomorph q 2).toHomotopyEquiv⟩

/-- The second integral homology of the ordinary critical circle Rips complex has
continuum rank. -/
theorem criticalCircleRipsSecondHomology_rank :
    Module.rank ℤ
      (((singularChains ℤ).obj (TopCat.of (Realization criticalCircleRipsComplex))).homology 2) =
      Cardinal.continuum := by
  rw [criticalCircleRipsSecondHomologyLinearEquiv.rank_eq, rank_finsupp_self',
    criticalCirclePhase_card]

/-- The second integral homology distinguishes the ordinary Rips realization and the
metric thickening at the circle's critical scale in Example C.3. -/
theorem exampleC3_not_homotopyEquiv_thickening :
    ¬ Nonempty (Realization criticalCircleRipsComplex ≃ₕ
      ComplexThickening
        (vietorisRipsLe (Discontinuity.AngSphere (EuclideanSpace ℝ (Fin 2)))
          circleRipsCriticalScale)) := by
  rintro ⟨e⟩
  rw [circleRipsCriticalScale_eq] at e
  let R := ModuleCat.of ℤ ℤ
  obtain ⟨q⟩ := theorem_5_4_circle (E := EuclideanSpace ℝ (Fin 2)) (by simp)
  have h₂ : CategoryTheory.Limits.IsZero
      ((reducedSingularHomologyFunctor R 2).obj (TopCat.of (Examples.Sphere 3))) :=
    isZero_reducedSingularHomologyFunctor_sphere_of_ne R (n := 3) (by simp) (by decide)
  have hzero : CategoryTheory.Limits.IsZero
      (((singularChains ℤ).obj (TopCat.of (Realization criticalCircleRipsComplex))).homology 2) :=
    (h₂.of_iso ((reducedSingularHomologySuccIso R 1).app (TopCat.of (Examples.Sphere 3))).symm).of_iso
      ((e.trans q).singularHomologyIso R 2)
  have hs : Subsingleton (Set.Ioo 0 circleRipsCriticalScale →₀ ℤ) :=
    criticalCircleRipsSecondHomologyLinearEquiv.toEquiv.subsingleton_congr.mp
      (ModuleCat.isZero_iff_subsingleton.mp hzero)
  let a : Set.Ioo 0 circleRipsCriticalScale :=
    ⟨circleRipsCriticalScale / 2, by linarith [circleRipsCriticalScale_pos],
      by linarith [circleRipsCriticalScale_pos]⟩
  have h := congrArg (fun f : Set.Ioo 0 circleRipsCriticalScale →₀ ℤ => f a)
    (hs.elim (Finsupp.single a 1) 0)
  simp at h

end MetricReconstruction
