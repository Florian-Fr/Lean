module

public import TopComb.MW.Main.LMLAssembly
public import TopComb.MW.LML.FixedCollar

@[expose] public section

/-!
# From an enlarged tube to the relative local model

The fixed-sheet neighborhood is constructed only for the initially chosen tube.
An adjusted tube need only have the same image and boundary image. The second
application of ribbon unknotting then gives a chart onto the same fixed-sheet ball.
-/

namespace TopComb.MW.LinearFrame.LML

open Set

/-- Produce the fixed-sheet chart and its full reparametrization property from
the embedded extended tube and moving-boundary ribbon unknotting. -/
theorem RelativeProblem.exists_fixedChart {k : ℕ} (B : RelativeProblem k)
    (T : ExtendedTube B.data B.annulus) (unknot : MovingRibbonStmt k B.data.q' B.nr) :
    ∃ Q : FixedChart T.toParametrizedTube, Q.CanRechart := by
  obtain ⟨C⟩ := T.exists_collaredTube B.dimension B.end_eq
  obtain ⟨Q⟩ := exists_fixedChart_of_collaredTube C unknot
  exact ⟨Q,fun _ hi hb => Q.exists_reparametrize unknot hi hb⟩

/-- Pointwise assembly from an actual extended tube, moving-boundary unknotting and
the upper construction for the initial chart. -/
theorem RelativeProblem.hasRelativeLocalModel {k : ℕ} (B : RelativeProblem k)
    (T : ExtendedTube B.data B.annulus) (unknot : MovingRibbonStmt k B.data.q' B.nr)
    (upper : ∀ Q : FixedChart T.toParametrizedTube, Nonempty (UpperConstruction Q)) :
    HasRelativeLocalModel B.data B.annulus := by
  obtain ⟨Q,rechart⟩ := B.exists_fixedChart T unknot
  obtain ⟨U⟩ := upper Q
  obtain ⟨Q',hbox⟩ := rechart U.adjusted U.tube_image U.tube_boundary
  obtain ⟨ext⟩ := U.extend Q' hbox
  obtain ⟨H⟩ := ext.nonempty_upperChart
  exact H.hasRelativeLocalModel B.inj B.end_eq B.mapsTo

/-- LML from existence of the extended tube, moving-boundary ribbon unknotting
in its metastable range, and the upper construction. Fixed-sheet regular neighborhoods
and their relative parametrizations are provided by the preceding theorems. -/
theorem lmlInput_of_extendedTubes (k : ℕ)
    (tube : ∀ B : RelativeProblem k, Nonempty (ExtendedTube B.data B.annulus))
    (unknot : ∀ q n, k+q+k+3 ≤ n → MovingRibbonStmt k q n)
    (upper : ∀ (B : RelativeProblem k) (T : ExtendedTube B.data B.annulus)
      (Q : FixedChart T.toParametrizedTube), Nonempty (UpperConstruction Q)) : LMLInput k := by
  intro d ni nr D hdim hrank A hpl hi hend hm hoff
  let B : RelativeProblem k := ⟨d,ni,nr,D,hdim,hrank,A,hpl,hi,hend,hm,hoff⟩
  obtain ⟨T⟩ := tube B
  exact B.hasRelativeLocalModel T (unknot _ _ (fixedRibbon_range D)) (upper B T)

end TopComb.MW.LinearFrame.LML
