module

public import MetricReconstruction.PersistenceTameDiagramPoints
public import MetricReconstruction.PersistenceTameMatching

@[expose] public section

open CategoryTheory
open scoped NNReal ENNReal

namespace MetricReconstruction

/-- The interior diagram of a q-tame persistence module is locally finite in the
sense needed for bottleneck matching. -/
theorem persistenceInteriorDiagramBar_locallyFinite {k : Type*} [Field k]
    (V : ℝ≥0 ⥤ ModuleCat k) (hV : IsQTamePersistenceModule V) :
    PersistenceFamilyLocallyFinite (persistenceInteriorDiagramBar V) := by
  constructor
  · intro b d η hη
    exact finite_persistenceInteriorDiagramLabels_in_window V hV b d hη
  · intro b
    exact Set.finite_empty.subset fun j hj =>
      (ENNReal.coe_ne_top (r := j.1.val.2) hj.2).elim

end MetricReconstruction
