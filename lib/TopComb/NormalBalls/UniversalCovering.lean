module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TopComb.NormalBalls.Geodesics
import TauCeti.AlgebraicTopology.UniversalCover.SemilocallySimplyConnected

/-!
# Universal coverings of spaces of curvature bounded above

Normal balls are contractible, so a path-connected space of curvature bounded above has a simply
connected covering space (`CurvatureBoundedAbove.exists_isCoveringMap`).

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Remark 9.1.18.
-/

@[expose] public section

open TauCeti

universe u

namespace TopComb.NormalBalls

/-- **Universal coverings** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Remark 9.1.18): a path-connected space of curvature bounded above has a simply connected covering
space. -/
theorem CurvatureBoundedAbove.exists_isCoveringMap (X : Type u) [MetricSpace X]
    [PathConnectedSpace X] [CurvatureBoundedAbove X] :
    ∃ (E : Type u) (_ : TopologicalSpace E) (q : E → X),
      IsCoveringMap q ∧ SimplyConnectedSpace E := by
  have := CurvatureBoundedAbove.stronglyLocallyContractibleSpace (X := X)
  exact (semilocallySimplyConnectedSpace_iff_exists_isCoveringMap_and_simplyConnectedSpace X).1
    inferInstance

end TopComb.NormalBalls
