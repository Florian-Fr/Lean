module

public import TopComb.MetricThickening.CriticalSphere.SphereChordal
public import MetricReconstruction.SphereCritical

@[expose] public section

/-!
# Chordal versions of Proposition 5.3

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/SphereChordal.lean`), where they are also used for
arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The chordal diameter of an inscribed regular simplex. -/
@[reducible] alias regularSimplexChord := TopComb.CriticalSphere.regularSimplexChord
alias regularSimplexChord_pos := TopComb.CriticalSphere.regularSimplexChord_pos
alias regularSimplexChord_le_two := TopComb.CriticalSphere.regularSimplexChord_le_two
alias arcsin_regularSimplexChord := TopComb.CriticalSphere.arcsin_regularSimplexChord
alias regularSimplexAngle_pos := TopComb.CriticalSphere.regularSimplexAngle_pos
/-- Proposition 5.3 for the closed chordal thickening below the regular-simplex diameter. -/
alias proposition_5_3_subcritical_chordal_le :=
  TopComb.CriticalSphere.proposition_5_3_subcritical_chordal_le
/-- Proposition 5.3 for the open chordal thickening through the regular-simplex diameter. -/
alias proposition_5_3_through_critical_chordal_lt :=
  TopComb.CriticalSphere.proposition_5_3_through_critical_chordal_lt
/-- At the critical diameter, the chordal and angular metrics give the same thickening topology. -/
@[reducible] alias criticalChordAngleHomeomorph :=
  TopComb.CriticalSphere.criticalChordAngleHomeomorph
/-- The set of laws on the full regular simplices in the critical chordal thickening. -/
@[reducible] alias regularSimplexChordalLaws := TopComb.CriticalSphere.regularSimplexChordalLaws
/-- Proposition 5.3 for the critical closed chordal thickening with the open regular simplices
removed. -/
alias proposition_5_3_critical_chordal := TopComb.CriticalSphere.proposition_5_3_critical_chordal

end MetricReconstruction
