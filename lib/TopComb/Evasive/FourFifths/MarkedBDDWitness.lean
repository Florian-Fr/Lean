module

public import TopComb.Evasive.FourFifths.WitnessPart0
public import TopComb.Evasive.FourFifths.WitnessPart1
public import TopComb.Evasive.FourFifths.WitnessPart2
public import TopComb.Evasive.FourFifths.WitnessPart3
public import TopComb.Evasive.FourFifths.WitnessPart4
public import TopComb.Evasive.FourFifths.WitnessPart5
public import TopComb.Evasive.FourFifths.WitnessPart6
public import TopComb.Evasive.FourFifths.WitnessPart7
public import TopComb.Evasive.FourFifths.WitnessPart8
public import TopComb.Evasive.FourFifths.WitnessPart9
public import TopComb.Evasive.FourFifths.WitnessPart10
public import TopComb.Evasive.FourFifths.WitnessPart11
public import TopComb.Evasive.FourFifths.WitnessPart12
public import TopComb.Evasive.FourFifths.WitnessPart13
public import TopComb.Evasive.FourFifths.WitnessPart14
public import TopComb.Evasive.FourFifths.WitnessPart15
public import TopComb.Evasive.FourFifths.WitnessPart16
public import TopComb.Evasive.FourFifths.WitnessPart17
public import TopComb.Evasive.FourFifths.WitnessPart18
public import TopComb.Evasive.FourFifths.WitnessPart19
public import TopComb.Evasive.FourFifths.WitnessPart20
public import TopComb.Evasive.FourFifths.WitnessPart21
public import TopComb.Evasive.FourFifths.WitnessPart22
public import TopComb.Evasive.FourFifths.BDDVerified

@[expose] public section

namespace TopComb.Evasive.FiveBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def witnessCerts : List WitnessCert := [witness0,witness1,witness2,witness3,witness4,witness5,witness6,witness7,witness8,witness9,witness10,witness11,witness12,witness13,witness14,witness15,witness16,witness17,witness18,witness19,witness20,witness21,witness22]
def clauses : List (List (Fin 544) × List (Fin 544)) := witnessCerts.map fun c => (c.pos,c.neg)
theorem witnessCerts_valid : ∀ c ∈ witnessCerts, WitnessCertValid c := by
  intro c hc
  simp only [witnessCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact witness0_valid
  · exact witness1_valid
  · exact witness2_valid
  · exact witness3_valid
  · exact witness4_valid
  · exact witness5_valid
  · exact witness6_valid
  · exact witness7_valid
  · exact witness8_valid
  · exact witness9_valid
  · exact witness10_valid
  · exact witness11_valid
  · exact witness12_valid
  · exact witness13_valid
  · exact witness14_valid
  · exact witness15_valid
  · exact witness16_valid
  · exact witness17_valid
  · exact witness18_valid
  · exact witness19_valid
  · exact witness20_valid
  · exact witness21_valid
  · exact witness22_valid
theorem clauses_sound {v : Value} (h : MarkedAxioms v) :
    ∀ c ∈ clauses, (∃ i ∈ c.1, assignment v i = true) ∨ (∃ i ∈ c.2, assignment v i = false) := by
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.1 hc
  exact WitnessCertValid.sound h (witnessCerts_valid w hw)

theorem clauses_eq_bdd : clauses = TopComb.Evasive.FourFifths.BDDSemantics.clauses := by decide
theorem bdd_clauses_sound {v : Value} (h : MarkedAxioms v) :
    ∀ c ∈ TopComb.Evasive.FourFifths.BDDSemantics.clauses, (∃ i ∈ c.1, assignment v i = true) ∨
      (∃ i ∈ c.2, assignment v i = false) := by
  rw [← clauses_eq_bdd]
  exact clauses_sound h
end TopComb.Evasive.FiveBlocks
