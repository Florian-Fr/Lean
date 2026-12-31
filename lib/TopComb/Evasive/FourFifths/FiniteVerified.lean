module

public import TopComb.Evasive.FourFifths.MarkedNoSolution
public import TopComb.Evasive.FourFifths.VerifiedUnsat

@[expose] public section

namespace TopComb.Evasive.FiveBlocks

/-- The five-marked-vertex obstruction, with all finite checks and the
    exhaustive Boolean contradiction discharged by kernel-verified certificates. -/
theorem marked_no_solution (v : Value) : ¬ MarkedAxioms v :=
  marked_no_solution_of_unsat TopComb.Evasive.FourFifths.Certificate.formula_unsat v

end TopComb.Evasive.FiveBlocks
