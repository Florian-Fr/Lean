module

public import NeuralCodes.CookLevin
public import NeuralCodes.SatMachine
public import NeuralCodes.SatParse
public import NeuralCodes.SatCheck

/-!
# NP-completeness of the source language for Lemma 5.17

The certificate is a list of values in variable order. The clause checks apply only
before the delimiter and reject malformed input. A positive instance has a certificate
of length at most the length of the formula.

For the incidence-table problems a reduction must also give valid tables on negative
inputs. The equivalences below isolate the corresponding polynomial time reductions.
-/

@[expose] public section

namespace NeuralCodes.Cook

/-- Soundness for arbitrary certificates, including certificates longer than the input. -/
theorem Cert.sound {w z : List Bool} (h : Cert.Accept (joint w z)) : SAT.threeSAT w := by
  obtain ⟨m, l, rfl, hb⟩ := (Cert.accept_iff w z).mp h
  exact Cert.body_sound hb

/-- One bit per variable suffices for a satisfying assignment. -/
theorem threeSAT_iff (w : List Bool) :
    SAT.threeSAT w ↔ ∃ z : List Bool, z.length ≤ w.length ∧ Cert.Accept (joint w z) := by
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := Cert.body_complete h
    exact ⟨z, hz, (Cert.accept_iff w z).mpr he⟩
  rintro ⟨z, -, ha⟩
  exact Cert.sound ha

/-- Membership in NP for the binary language used by the tableau reduction. -/
theorem threeSAT_inNP : VerifierNP SAT.threeSAT := by
  obtain ⟨f, M, hm, hf⟩ := Cert.accept_machine
  refine ⟨f, M, Polynomial.X, hm, fun _ _ h => Cert.sound ((hf _).mp h), ?_⟩
  intro w h
  obtain ⟨z, hz, ha⟩ := (threeSAT_iff w).mp h
  exact ⟨z, by simpa using hz, (hf _).mpr ha⟩

/-- NP-completeness for the unary-block encoding of three-literal formulas. -/
theorem threeSAT_complete : VerifierNP SAT.threeSAT ∧ Hard SAT.threeSAT :=
  ⟨threeSAT_inNP, threeSAT_hard⟩

/-- A valid table problem is NP-hard exactly when 3-SAT reduces to it. -/
theorem tableHard_iff (P : Tape → Prop → Prop) :
    TableHard P ↔ PolyReduces SAT.threeSAT P :=
  ⟨fun h => h _ threeSAT_inNP, threeSAT_hard.table⟩

/-- A reduction criterion for Lemma 5.17 on explicit face tables. -/
theorem lemma_5_17_iff :
    InNP collapsibleTapes ∧ TableHard collapseProblem ↔
      PolyReduces SAT.threeSAT collapseProblem :=
  (and_iff_right lemma_5_17_language_inNP).trans (tableHard_iff _)

/-- The hardness direction of Theorem 5.18 on codeword tables. -/
theorem theorem_5_18_hard_iff :
    TableHard greatnessProblem ↔ PolyReduces SAT.threeSAT greatnessProblem :=
  tableHard_iff _

/-- A single polynomial time reduction to face tables suffices for both hardness results. -/
theorem hardness_pair_iff :
    TableHard collapseProblem ∧ TableHard greatnessProblem ↔
      PolyReduces SAT.threeSAT collapseProblem := by
  refine ⟨fun h => (tableHard_iff _).mp h.1, fun h => ?_⟩
  exact ⟨threeSAT_hard.table h, threeSAT_hard.table (theorem_5_18_polyTime h)⟩

end NeuralCodes.Cook
