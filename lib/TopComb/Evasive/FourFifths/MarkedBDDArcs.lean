module

public import TopComb.Evasive.FourFifths.MarkedArcs
public import TopComb.Evasive.FourFifths.BDDVerified

@[expose] public section

namespace TopComb.Evasive.FiveBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem ones_eq_bdd : ones = TopComb.Evasive.FourFifths.BDDSemantics.ones := by decide
theorem zeros_eq_bdd : zeros = TopComb.Evasive.FourFifths.BDDSemantics.zeros := by decide
theorem arcs_eq_bdd : arcs = TopComb.Evasive.FourFifths.BDDSemantics.arcs := by decide
theorem bdd_ones_sound {v : Value} (h : MarkedAxioms v) :
    ∀ i ∈ TopComb.Evasive.FourFifths.BDDSemantics.ones, assignment v i = true := by
  rw [← ones_eq_bdd]
  exact ones_sound h
theorem bdd_zeros_sound {v : Value} (h : MarkedAxioms v) :
    ∀ i ∈ TopComb.Evasive.FourFifths.BDDSemantics.zeros, assignment v i = false := by
  rw [← zeros_eq_bdd]
  exact zeros_sound h
theorem bdd_arcs_sound {v : Value} (h : MarkedAxioms v) :
    ∀ a ∈ TopComb.Evasive.FourFifths.BDDSemantics.arcs, assignment v a.1 = true → assignment v a.2 = true := by
  rw [← arcs_eq_bdd]
  exact arcs_sound h
end TopComb.Evasive.FiveBlocks
