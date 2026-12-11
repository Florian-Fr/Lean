module

public import TopComb.MW.Main.LMLHudsonCuts
public import TopComb.MW.Main.LMLSplitMarkedPair
public import TopComb.MW.Main.LMLZeroFraming

@[expose] public section

/-! # The relative local model for a zero-sphere -/

namespace TopComb.MW.LinearFrame.LML

open TopComb.MW.LML

/-- For zero-dimensional cores the tube, both fixed-sheet charts, the upper
ball pair, and the relative framing are all constructed from the input. -/
theorem lmlInput_zero_of_complementaryUnknot
    (unknot : ∀ B : RelativeProblem 0, FixedBoundaryProductAt 0 (B.data.q'+B.data.ca) (B.d-1)) :
    LMLInput 0 :=
  lmlInput_zero_of_fixedCharts RelativeProblem.exists_fixedChart_zero unknot

end TopComb.MW.LinearFrame.LML

namespace TopComb.MW

/-- The relative local model lemma for every admissible two-point core and
every prescribed annulus, in all admissible ambient and sheet dimensions. -/
theorem lmlInput_zero : LMLInput 0 :=
  LinearFrame.LML.lmlInput_zero_of_complementaryUnknot fun B =>
    LinearFrame.LML.fixedBoundaryProductAt_surgery B.data LML.fixedBoundaryProduct

end TopComb.MW
