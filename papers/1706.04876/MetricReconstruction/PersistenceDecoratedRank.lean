module

public import MetricReconstruction.PersistenceTameDecoratedFiniteDiagram
public import MetricReconstruction.PersistenceTameEssentialDecorations

@[expose] public section

/-!
# Off-diagonal rank recovery from decorated diagrams

The first birth cell counts classes born by the source and dying between the
target and a later cutoff. Once the rank at that cutoff has stabilized, the
finite count together with the essential labels recovers the original rank.
-/

noncomputable section

open CategoryTheory
open scoped BigOperators Classical NNReal

namespace MetricReconstruction

variable {k : Type*} [Field k] (V : ℝ≥0 ⥤ ModuleCat k)

/-- Every strict structure-map rank is the count of the essential labels alive
at the source plus the decorated finite-death count for any sufficiently late cutoff. -/
theorem exists_persistenceRank_eq_decoratedCounts (hV : IsQTamePersistenceModule V)
    {s t : ℝ≥0} (hst : s < t) :
    ∃ D : ℝ≥0, ∃ htD : t ≤ D, ∀ d : ℝ≥0, ∀ hDd : D ≤ d,
      persistenceRank V hst.le =
        (∑ p ∈ ((PersistenceDiagramRectangle.paddedFromZero hst (htD.trans hDd)).finite_pointSupport
          hV.padAtZero (PersistenceDiagramRectangle.paddedFromZero_left_pos hst (htD.trans hDd))).toFinset,
          persistenceFiniteDecoratedContribution V (PersistenceDiagramRectangle.unpaddedPoint p)
            (fun birth death =>
              PersistenceDiagramRectangle.firstBirthCell s birth (PersistenceDiagramRectangle.unpaddedPoint p).1 ∧
                death.InCell t d (PersistenceDiagramRectangle.unpaddedPoint p).2)) +
        Nat.card {j : PersistenceEssentialLabel V // persistenceEssentialAlive V j s} := by
  obtain ⟨T, hsT, hT⟩ := hV.exists_persistenceRank_eq_essentialRank s
  refine ⟨max t T, le_max_left _ _, fun d hd => ?_⟩
  have htd := (le_max_left t T).trans hd
  have hTd := (le_max_right t T).trans hd
  rw [← PersistenceDiagramRectangle.countFromZero_eq_sum_finiteDecoratedContribution V hV hst htd,
    card_persistenceEssentialLabels_alive V hV,
    PersistenceDiagramRectangle.persistenceRectangleCountFromZero,
    show persistenceRank V (hst.le.trans htd) = _ from hT d hTd]
  have hle := persistenceEssentialRank_le_rank V hst
  omega

end MetricReconstruction
