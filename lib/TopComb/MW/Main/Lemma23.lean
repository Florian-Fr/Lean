module

public import TopComb.Unknot.BlisterProof
public import TopComb.Unknot.Lemma23Stage
public import TopComb.Unknot.Lemma23Start

/-!
# Zeeman's Lemma 23

`TopComb.MW.lemma23Stmt : Lemma23Stmt` assembles three proofs:
* the hanging blisters (`TopComb.blisterStmt`, `BlisterStmt` with the frontier clauses (Fr1),
  (Fr2));
* the stage of Lemma 23 from the blisters (`TopComb.Stage23.lemma23StageStmt_fin`, stated against
  `BlisterFrStmt`, verbatim `BlisterStmt`);
* the start lemma (`TopComb.Lemma23Start.lemma23Stmt_of_stage`).

`BlisterFrStmt` and `BlisterStmt` are the same proposition (`blisterFrStmt` is `blisterStmt`, by
definitional unfolding).
-/

@[expose] public section

namespace TopComb.MW

/-- The blisters, in the form the stage consumes (the two statements are verbatim equal). -/
theorem blisterFrStmt : BlisterFrStmt := blisterStmt

/-- **Zeeman's Lemma 23** [Zeeman, Seminar on combinatorial topology, Ch. IV, Lemma 23]. -/
theorem lemma23Stmt : Lemma23Stmt :=
  Lemma23Start.lemma23Stmt_of_stage (Stage23.lemma23StageStmt_fin blisterFrStmt)

end TopComb.MW
