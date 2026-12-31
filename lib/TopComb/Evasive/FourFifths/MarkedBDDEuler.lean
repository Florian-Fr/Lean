module

public import TopComb.Evasive.FourFifths.EulerPart0
public import TopComb.Evasive.FourFifths.EulerPart1
public import TopComb.Evasive.FourFifths.EulerPart2
public import TopComb.Evasive.FourFifths.EulerPart3
public import TopComb.Evasive.FourFifths.EulerPart4
public import TopComb.Evasive.FourFifths.EulerPart5
public import TopComb.Evasive.FourFifths.EulerPart6
public import TopComb.Evasive.FourFifths.EulerPart7
public import TopComb.Evasive.FourFifths.EulerPart8
public import TopComb.Evasive.FourFifths.EulerPart9
public import TopComb.Evasive.FourFifths.EulerPart10
public import TopComb.Evasive.FourFifths.EulerPart11
public import TopComb.Evasive.FourFifths.EulerPart12
public import TopComb.Evasive.FourFifths.EulerPart13
public import TopComb.Evasive.FourFifths.EulerPart14
public import TopComb.Evasive.FourFifths.EulerPart15
public import TopComb.Evasive.FourFifths.EulerPart16
public import TopComb.Evasive.FourFifths.EulerPart17
public import TopComb.Evasive.FourFifths.EulerPart18
public import TopComb.Evasive.FourFifths.EulerPart19
public import TopComb.Evasive.FourFifths.EulerPart20
public import TopComb.Evasive.FourFifths.EulerPart21
public import TopComb.Evasive.FourFifths.BDDVerified

@[expose] public section

namespace TopComb.Evasive.FiveBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def eulerCerts : List EulerCert := [eulerCert0,eulerCert1,eulerCert2,eulerCert3,eulerCert4,eulerCert5,eulerCert6,eulerCert7,eulerCert8,eulerCert9,eulerCert10,eulerCert11,eulerCert12,eulerCert13,eulerCert14,eulerCert15,eulerCert16,eulerCert17,eulerCert18,eulerCert19,eulerCert20,eulerCert21]
def equations : List Weighted := eulerCerts.map EulerCert.equation

theorem eulerCerts_sound {v : Value} (h : MarkedAxioms v) :
    ∀ c ∈ eulerCerts, indexedSum (assignment v) c.equation = 0 := by
  intro c hc
  simp only [eulerCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact EulerCert.sound h eulerCert0_geom eulerCert0_terms
  · exact EulerCert.sound h eulerCert1_geom eulerCert1_terms
  · exact EulerCert.sound h eulerCert2_geom eulerCert2_terms
  · exact EulerCert.sound h eulerCert3_geom eulerCert3_terms
  · exact EulerCert.sound h eulerCert4_geom eulerCert4_terms
  · exact EulerCert.sound h eulerCert5_geom eulerCert5_terms
  · exact EulerCert.sound h eulerCert6_geom eulerCert6_terms
  · exact EulerCert.sound h eulerCert7_geom eulerCert7_terms
  · exact EulerCert.sound h eulerCert8_geom eulerCert8_terms
  · exact EulerCert.sound h eulerCert9_geom eulerCert9_terms
  · exact EulerCert.sound h eulerCert10_geom eulerCert10_terms
  · exact EulerCert.sound h eulerCert11_geom eulerCert11_terms
  · exact EulerCert.sound h eulerCert12_geom eulerCert12_terms
  · exact EulerCert.sound h eulerCert13_geom eulerCert13_terms
  · exact EulerCert.sound h eulerCert14_geom eulerCert14_terms
  · exact EulerCert.sound h eulerCert15_geom eulerCert15_terms
  · exact EulerCert.sound h eulerCert16_geom eulerCert16_terms
  · exact EulerCert.sound h eulerCert17_geom eulerCert17_terms
  · exact EulerCert.sound h eulerCert18_geom eulerCert18_terms
  · exact EulerCert.sound h eulerCert19_geom eulerCert19_terms
  · exact EulerCert.sound h eulerCert20_geom eulerCert20_terms
  · exact EulerCert.sound h eulerCert21_geom eulerCert21_terms
theorem equations_sound {v : Value} (h : MarkedAxioms v) :
    ∀ e ∈ equations, indexedSum (assignment v) e = 0 := by
  intro e he
  obtain ⟨c,hc,rfl⟩ := List.mem_map.1 he
  exact eulerCerts_sound h c hc

theorem equations_eq_bdd : equations = TopComb.Evasive.FourFifths.BDDSemantics.equations := by decide

theorem bdd_equations_sound {v : Value} (h : MarkedAxioms v) :
    ∀ e ∈ TopComb.Evasive.FourFifths.BDDSemantics.equations, TopComb.Evasive.FourFifths.BDDSemantics.eqValue (assignment v) e = 0 := by
  rw [← equations_eq_bdd]
  exact equations_sound h

end TopComb.Evasive.FiveBlocks
