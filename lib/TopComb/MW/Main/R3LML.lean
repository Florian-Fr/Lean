module

public import TopComb.MW.LML.Statement
public import TopComb.MW.LinearFrame.Bridge.Final
public import TopComb.MW.GenPos.PushOff
public import TopComb.MW.GenPos.PushOneMain
public import TopComb.MW.GenPos.PushOffAll

/-!
# The surgery step from LML(k) and the push-off

A relative local model gives the killing annulus via its two tube clauses. The push-off
and the model swap are proved for every `k`. The surgery step therefore takes LML as
its only geometric hypothesis.
-/

@[expose] public section

namespace TopComb.MW

open LinearFrame

/-- One surgery step in each dimension, assuming the relative local model lemma. -/
theorem surgStepStmt_all (hL : ∀ k, LMLInput k) (k : ℕ) : L4.SurgStepStmt k :=
  surgStepStmt_of_lml_clauses (hL k) (pushOffStmt k)

end TopComb.MW
