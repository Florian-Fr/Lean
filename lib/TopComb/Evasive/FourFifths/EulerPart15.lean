module

public import TopComb.Evasive.FourFifths.MarkedEulerCertBase

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def eqRel15_0 : List SignedRel := [
  ⟨⟨0,7,3,0⟩,1⟩,
  ⟨⟨19,7,65,0⟩,-1⟩,
  ⟨⟨164,7,42,32⟩,-1⟩,
  ⟨⟨183,7,335,0⟩,1⟩,
  ⟨⟨328,7,42,33⟩,-1⟩,
  ⟨⟨347,7,335,1⟩,1⟩,
  ⟨⟨492,7,317,64⟩,1⟩,
  ⟨⟨511,7,529,0⟩,-1⟩,
  ⟨⟨512,7,15,64⟩,-1⟩,
  ⟨⟨531,7,348,32⟩,1⟩,
  ⟨⟨676,7,58,32⟩,1⟩,
  ⟨⟨695,7,408,32⟩,-1⟩,
  ⟨⟨840,7,58,33⟩,1⟩,
  ⟨⟨859,7,408,33⟩,-1⟩,
  ⟨⟨1004,7,329,64⟩,-1⟩,
  ⟨⟨1023,7,541,0⟩,1⟩
]
theorem eqRel15_0_valid : eqRel15_0.all (fun t => decide (t.rel.x = 7 ∧ RelValid t.rel)) = true := by decide
theorem eqRel15_0_sound : ∀ t ∈ eqRel15_0, t.rel.x = 7 ∧ RelValid t.rel :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp eqRel15_0_valid t ht)
def eulerCert15 : EulerCert := ⟨7,30,[512,328,164,19],
[eqRel15_0].flatten,
[(3,1),(15,-1),(42,-2),(58,2),(65,-1),(317,1),(329,-1),(335,2),(348,1),(408,-2),(529,-1),(541,1)]⟩

theorem eulerCert15_geom : EulerGeometryValid eulerCert15 := by decide
theorem eulerCert15_terms : EulerTermsValid eulerCert15 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro t ht
    simp only [eulerCert15, List.flatten_cons, List.flatten_nil, List.mem_append, List.not_mem_nil, or_false] at ht
    exact eqRel15_0_sound t ht
  · decide
end TopComb.Evasive.FiveBlocks
