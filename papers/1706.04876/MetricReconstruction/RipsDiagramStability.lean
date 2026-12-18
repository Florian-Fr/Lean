module

public import MetricReconstruction.PersistenceTameDiagramStability
public import MetricReconstruction.RipsTamePersistence

@[expose] public section

/-!
# Bottleneck stability of Rips thickening diagrams

Total boundedness gives q-tameness in both Rips conventions. Algebraic stability
turns the Gromov–Hausdorff interleaving bound into a bottleneck bound in every degree.
-/

noncomputable section

open Metric Set
open scoped NNReal ENNReal

namespace MetricReconstruction

universe u

variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

/-- The closed Rips thickening diagrams of totally bounded metric spaces satisfy
the bottleneck bound in every homological degree. -/
theorem corollary_6_13_closed_totallyBounded
    (hX : TotallyBounded (univ : Set X)) (hY : TotallyBounded (univ : Set Y))
    (k : Type u) [Field k] (i : ℕ) :
    persistenceBottleneckDistance (persistenceDiagramBar (closedRipsThickeningPersistence X k i))
      (persistenceDiagramBar (closedRipsThickeningPersistence Y k i)) ≤
        2 * correspondenceEGHDist X Y :=
  (persistenceDiagramBottleneckDistance_le_interleavingDist
    (isQTame_vietorisRipsLe_thickening hX k i) (isQTame_vietorisRipsLe_thickening hY k i)).trans
      (vietorisRipsLe_thickening_interleavingDist_le_of_metricSpace (ModuleCat.{u} k) (ModuleCat.of k k) i X Y)

/-- The open Rips thickening diagrams of totally bounded metric spaces satisfy
the bottleneck bound in every homological degree. -/
theorem corollary_6_13_open_totallyBounded
    (hX : TotallyBounded (univ : Set X)) (hY : TotallyBounded (univ : Set Y))
    (k : Type u) [Field k] (i : ℕ) :
    persistenceBottleneckDistance (persistenceDiagramBar (openRipsThickeningPersistence X k i))
      (persistenceDiagramBar (openRipsThickeningPersistence Y k i)) ≤
        2 * correspondenceEGHDist X Y :=
  (persistenceDiagramBottleneckDistance_le_interleavingDist
    (isQTame_vietorisRipsLt_thickening hX k i) (isQTame_vietorisRipsLt_thickening hY k i)).trans
      (vietorisRipsLt_thickening_interleavingDist_le_of_metricSpace (ModuleCat.{u} k) (ModuleCat.of k k) i X Y)

/-- On a totally bounded space, open and closed Rips thickening diagrams admit
a zero-cost matching in every homological degree. -/
theorem nonempty_openClosedRipsDiagramMatching_zero
    (hX : TotallyBounded (univ : Set X)) (k : Type u) [Field k] (i : ℕ) :
    Nonempty (PersistencePartialMatching
      (persistenceDiagramBar (openRipsThickeningPersistence X k i))
      (persistenceDiagramBar (closedRipsThickeningPersistence X k i)) 0) := by
  have hLt := isQTame_vietorisRipsLt_thickening hX k i
  have hLe := isQTame_vietorisRipsLe_thickening hX k i
  apply (nonempty_persistencePartialMatching_iff_bottleneckDistance_le
    (persistenceDiagramBar_locallyFinite hLt) (persistenceDiagramBar_locallyFinite hLe)).mpr
  have h := persistenceDiagramBottleneckDistance_le_interleavingDist hLt hLe
  simpa only [ENNReal.coe_zero, vietorisRipsLtLe_thickening_interleavingDist_eq_zero
    (ModuleCat.{u} k) (ModuleCat.of k k) i X] using h

end MetricReconstruction
