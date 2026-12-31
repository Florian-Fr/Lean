module

public import TopComb.Evasive.FourFifths.MarkedEulerCertBase

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def eqRel16_0 : List SignedRel := [
  ⟨⟨0,7,3,0⟩,1⟩,
  ⟨⟨19,7,65,0⟩,-1⟩,
  ⟨⟨492,7,317,64⟩,-1⟩,
  ⟨⟨511,7,529,0⟩,1⟩,
  ⟨⟨512,7,15,64⟩,-1⟩,
  ⟨⟨531,7,348,32⟩,1⟩,
  ⟨⟨1004,7,329,64⟩,1⟩,
  ⟨⟨1023,7,541,0⟩,-1⟩
]
theorem eqRel16_0_valid : eqRel16_0.all (fun t => decide (t.rel.x = 7 ∧ RelValid t.rel)) = true := by decide
theorem eqRel16_0_sound : ∀ t ∈ eqRel16_0, t.rel.x = 7 ∧ RelValid t.rel :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp eqRel16_0_valid t ht)
def eulerCert16 : EulerCert := ⟨7,31,[512,492,19],
[eqRel16_0].flatten,
[(3,1),(15,-1),(65,-1),(317,-1),(329,1),(348,1),(529,1),(541,-1)]⟩

theorem eulerCert16_geom : EulerGeometryValid eulerCert16 := by decide
theorem eulerCert16_terms : EulerTermsValid eulerCert16 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro t ht
    simp only [eulerCert16, List.flatten_cons, List.flatten_nil, List.mem_append, List.not_mem_nil, or_false] at ht
    exact eqRel16_0_sound t ht
  · decide
end TopComb.Evasive.FiveBlocks
