module

public import TopComb.Evasive.FourFifths.MarkedBDDArcs
public import TopComb.Evasive.FourFifths.MarkedBDDWitness

@[expose] public section

namespace TopComb.Evasive.FiveBlocks
open TopComb.Evasive.FourFifths.Certificate

theorem marked_no_solution_of_unsat_equations
    (hu : (initialFormula fastDb 38048).Unsat) (v : Value) (h : MarkedAxioms v)
    (he : ∀ e ∈ TopComb.Evasive.FourFifths.BDDSemantics.equations,
      TopComb.Evasive.FourFifths.BDDSemantics.eqValue (assignment v) e = 0) : False := by
  obtain ⟨a,ha⟩ := TopComb.Evasive.FourFifths.BDDSemantics.exists_satisfying_assignment (assignment v)
    (bdd_ones_sound h) (bdd_zeros_sound h) (bdd_arcs_sound h) he (bdd_clauses_sound h)
  rw [Std.Sat.CNF.unsat_iff_not_sat] at hu
  apply hu a
  apply Std.Sat.CNF.sat_of_all_mem_sat
  intro c hc
  rw [Std.Sat.CNF.Internal.mem_iff] at hc
  simp [initialFormula,List.mem_map] at hc
  obtain ⟨i,hi,rfl⟩ := hc
  exact (clauseSat_iff _ _).mp (ha i hi)

end TopComb.Evasive.FiveBlocks
