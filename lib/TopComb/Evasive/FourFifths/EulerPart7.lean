module

public import TopComb.Evasive.FourFifths.MarkedEulerCertBase

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def eqRel7_0 : List SignedRel := [
  ⟨⟨0,3,2,0⟩,1⟩,
  ⟨⟨1,3,8,0⟩,-1⟩,
  ⟨⟨14,3,45,18⟩,-1⟩,
  ⟨⟨15,3,55,0⟩,1⟩,
  ⟨⟨112,3,45,96⟩,-1⟩,
  ⟨⟨113,3,55,24⟩,1⟩,
  ⟨⟨126,3,310,0⟩,1⟩,
  ⟨⟨127,3,322,0⟩,-1⟩,
  ⟨⟨896,3,70,90⟩,-1⟩,
  ⟨⟨897,3,350,18⟩,1⟩,
  ⟨⟨910,3,338,18⟩,1⟩,
  ⟨⟨911,3,411,18⟩,-1⟩,
  ⟨⟨1008,3,338,96⟩,1⟩,
  ⟨⟨1009,3,411,96⟩,-1⟩,
  ⟨⟨1022,3,534,90⟩,-1⟩,
  ⟨⟨1023,3,540,0⟩,1⟩
]
theorem eqRel7_0_valid : eqRel7_0.all (fun t => decide (t.rel.x = 3 ∧ RelValid t.rel)) = true := by decide
theorem eqRel7_0_sound : ∀ t ∈ eqRel7_0, t.rel.x = 3 ∧ RelValid t.rel :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp eqRel7_0_valid t ht)
def eulerCert7 : EulerCert := ⟨3,3,[896,112,14,1],
[eqRel7_0].flatten,
[(2,1),(8,-1),(45,-2),(55,2),(70,-1),(310,1),(322,-1),(338,2),(350,1),(411,-2),(534,-1),(540,1)]⟩

theorem eulerCert7_geom : EulerGeometryValid eulerCert7 := by decide
theorem eulerCert7_terms : EulerTermsValid eulerCert7 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro t ht
    simp only [eulerCert7, List.flatten_cons, List.flatten_nil, List.mem_append, List.not_mem_nil, or_false] at ht
    exact eqRel7_0_sound t ht
  · decide
end TopComb.Evasive.FiveBlocks
