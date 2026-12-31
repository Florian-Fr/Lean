module

public import TopComb.Evasive.FourFifths.MarkedEulerCertBase

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def eqRel21_0 : List SignedRel := [
  ⟨⟨0,15,4,0⟩,1⟩,
  ⟨⟨149,15,195,6⟩,-1⟩,
  ⟨⟨34,15,79,2⟩,-1⟩,
  ⟨⟨183,15,336,0⟩,1⟩,
  ⟨⟨840,15,60,33⟩,-1⟩,
  ⟨⟨989,15,524,39⟩,1⟩,
  ⟨⟨874,15,428,35⟩,1⟩,
  ⟨⟨1023,15,542,0⟩,-1⟩
]
theorem eqRel21_0_valid : eqRel21_0.all (fun t => decide (t.rel.x = 15 ∧ RelValid t.rel)) = true := by decide
theorem eqRel21_0_sound : ∀ t ∈ eqRel21_0, t.rel.x = 15 ∧ RelValid t.rel :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp eqRel21_0_valid t ht)
def eulerCert21 : EulerCert := ⟨15,32,[840,34,149],
[eqRel21_0].flatten,
[(4,1),(60,-1),(79,-1),(195,-1),(336,1),(428,1),(524,1),(542,-1)]⟩

theorem eulerCert21_geom : EulerGeometryValid eulerCert21 := by decide
theorem eulerCert21_terms : EulerTermsValid eulerCert21 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro t ht
    simp only [eulerCert21, List.flatten_cons, List.flatten_nil, List.mem_append, List.not_mem_nil, or_false] at ht
    exact eqRel21_0_sound t ht
  · decide
end TopComb.Evasive.FiveBlocks
