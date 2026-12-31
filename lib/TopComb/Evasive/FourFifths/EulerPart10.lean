module

public import TopComb.Evasive.FourFifths.MarkedEulerCertBase

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def eqRel10_0 : List SignedRel := [
  ⟨⟨0,3,2,0⟩,1⟩,
  ⟨⟨1,3,8,0⟩,-1⟩,
  ⟨⟨126,3,310,0⟩,-1⟩,
  ⟨⟨127,3,322,0⟩,1⟩,
  ⟨⟨896,3,70,90⟩,-1⟩,
  ⟨⟨897,3,350,18⟩,1⟩,
  ⟨⟨1022,3,534,90⟩,1⟩,
  ⟨⟨1023,3,540,0⟩,-1⟩
]
theorem eqRel10_0_valid : eqRel10_0.all (fun t => decide (t.rel.x = 3 ∧ RelValid t.rel)) = true := by decide
theorem eqRel10_0_sound : ∀ t ∈ eqRel10_0, t.rel.x = 3 ∧ RelValid t.rel :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp eqRel10_0_valid t ht)
def eulerCert10 : EulerCert := ⟨3,27,[896,126,1],
[eqRel10_0].flatten,
[(2,1),(8,-1),(70,-1),(310,-1),(322,1),(350,1),(534,1),(540,-1)]⟩

theorem eulerCert10_geom : EulerGeometryValid eulerCert10 := by decide
theorem eulerCert10_terms : EulerTermsValid eulerCert10 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro t ht
    simp only [eulerCert10, List.flatten_cons, List.flatten_nil, List.mem_append, List.not_mem_nil, or_false] at ht
    exact eqRel10_0_sound t ht
  · decide
end TopComb.Evasive.FiveBlocks
