module

public import TopComb.Evasive.FourFifths.MarkedNoSolutionCore
public import TopComb.Evasive.FourFifths.MarkedBDDEuler

@[expose] public section

namespace TopComb.Evasive.FiveBlocks
open TopComb.Evasive.FourFifths.Certificate

/-- Exact finite marked-graph obstruction; the only remaining premise is
    the unsatisfiability of the independently generated, semantically checked CNF. -/
theorem marked_no_solution_of_unsat
    (hu : (initialFormula fastDb 38048).Unsat) (v : Value) : ¬ MarkedAxioms v :=
  fun h => marked_no_solution_of_unsat_equations hu v h (bdd_equations_sound h)

end TopComb.Evasive.FiveBlocks
