module

public import TopComb.Evasive.FourFifths.MarkedEulerCertBase

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def eqRel19_0 : List SignedRel := [
  ⟨⟨0,15,4,0⟩,1⟩,
  ⟨⟨7,15,43,0⟩,-1⟩,
  ⟨⟨8,15,16,9⟩,-1⟩,
  ⟨⟨15,15,59,0⟩,1⟩,
  ⟨⟨176,15,69,72⟩,-1⟩,
  ⟨⟨183,15,336,0⟩,1⟩,
  ⟨⟨184,15,349,0⟩,1⟩,
  ⟨⟨191,15,409,0⟩,-1⟩,
  ⟨⟨832,15,50,105⟩,-1⟩,
  ⟨⟨839,15,318,9⟩,1⟩,
  ⟨⟨840,15,60,33⟩,1⟩,
  ⟨⟨847,15,330,9⟩,-1⟩,
  ⟨⟨1008,15,340,96⟩,1⟩,
  ⟨⟨1015,15,533,72⟩,-1⟩,
  ⟨⟨1016,15,416,105⟩,-1⟩,
  ⟨⟨1023,15,542,0⟩,1⟩
]
theorem eqRel19_0_valid : eqRel19_0.all (fun t => decide (t.rel.x = 15 ∧ RelValid t.rel)) = true := by decide
theorem eqRel19_0_sound : ∀ t ∈ eqRel19_0, t.rel.x = 15 ∧ RelValid t.rel :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp eqRel19_0_valid t ht)
def eulerCert19 : EulerCert := ⟨15,8,[832,176,8,7],
[eqRel19_0].flatten,
[(4,1),(16,-1),(43,-1),(50,-1),(59,1),(60,1),(69,-1),(318,1),(330,-1),(336,1),(340,1),(349,1),(409,-1),(416,-1),(533,-1),(542,1)]⟩

theorem eulerCert19_geom : EulerGeometryValid eulerCert19 := by decide
theorem eulerCert19_terms : EulerTermsValid eulerCert19 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro t ht
    simp only [eulerCert19, List.flatten_cons, List.flatten_nil, List.mem_append, List.not_mem_nil, or_false] at ht
    exact eqRel19_0_sound t ht
  · decide
end TopComb.Evasive.FiveBlocks
