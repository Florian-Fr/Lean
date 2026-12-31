module

public import TopComb.Evasive.FourFifths.MarkedDataBase

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
structure RelCert where
  g : ℕ
  x : ℕ
  i : Fin 544
  p : Fin 120

def RelValid (r : RelCert) : Prop :=
  (graph r.g).map (TopComb.potentialEdgeEquiv (permAt r.p)).toEmbedding = graph (rep r.i).1 ∧
  (marks r.x).map (permAt r.p).toEmbedding = marks (rep r.i).2
noncomputable instance (r : RelCert) : Decidable (RelValid r) := by unfold RelValid; infer_instance

theorem RelValid.sound {v : Value} (h : MarkedAxioms v) {r : RelCert}
    (hr : RelValid r) : stateVal v (r.g,r.x) = assignment v r.i :=
  stateVal_relabel h _ _ (permAt r.p) hr.1 hr.2

end TopComb.Evasive.FiveBlocks
