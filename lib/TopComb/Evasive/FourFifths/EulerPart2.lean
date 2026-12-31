module

public import TopComb.Evasive.FourFifths.MarkedEulerCertBase

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def eqRel2_0 : List SignedRel := [
  ⟨⟨0,1,1,0⟩,1⟩,
  ⟨⟨1,1,7,0⟩,-1⟩,
  ⟨⟨14,1,37,18⟩,-1⟩,
  ⟨⟨15,1,53,0⟩,1⟩,
  ⟨⟨112,1,44,96⟩,-1⟩,
  ⟨⟨113,1,54,24⟩,1⟩,
  ⟨⟨126,1,309,0⟩,1⟩,
  ⟨⟨127,1,321,0⟩,-1⟩,
  ⟨⟨896,1,66,90⟩,-1⟩,
  ⟨⟨897,1,343,18⟩,1⟩,
  ⟨⟨910,1,333,18⟩,1⟩,
  ⟨⟨911,1,403,18⟩,-1⟩,
  ⟨⟨1008,1,337,96⟩,1⟩,
  ⟨⟨1009,1,410,96⟩,-1⟩,
  ⟨⟨1022,1,530,90⟩,-1⟩,
  ⟨⟨1023,1,539,0⟩,1⟩
]
theorem eqRel2_0_valid : eqRel2_0.all (fun t => decide (t.rel.x = 1 ∧ RelValid t.rel)) = true := by decide
theorem eqRel2_0_sound : ∀ t ∈ eqRel2_0, t.rel.x = 1 ∧ RelValid t.rel :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp eqRel2_0_valid t ht)
def eulerCert2 : EulerCert := ⟨1,3,[896,112,14,1],
[eqRel2_0].flatten,
[(1,1),(7,-1),(37,-1),(44,-1),(53,1),(54,1),(66,-1),(309,1),(321,-1),(333,1),(337,1),(343,1),(403,-1),(410,-1),(530,-1),(539,1)]⟩

theorem eulerCert2_geom : EulerGeometryValid eulerCert2 := by decide
theorem eulerCert2_terms : EulerTermsValid eulerCert2 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro t ht
    simp only [eulerCert2, List.flatten_cons, List.flatten_nil, List.mem_append, List.not_mem_nil, or_false] at ht
    exact eqRel2_0_sound t ht
  · decide
end TopComb.Evasive.FiveBlocks
