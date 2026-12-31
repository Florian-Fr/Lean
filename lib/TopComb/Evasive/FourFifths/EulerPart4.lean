module

public import TopComb.Evasive.FourFifths.MarkedEulerCertBase

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def eqRel4_0 : List SignedRel := [
  ⟨⟨0,1,1,0⟩,1⟩,
  ⟨⟨15,1,53,0⟩,-1⟩,
  ⟨⟨720,1,196,98⟩,-1⟩,
  ⟨⟨735,1,515,2⟩,1⟩,
  ⟨⟨288,1,80,97⟩,-1⟩,
  ⟨⟨303,1,419,1⟩,1⟩,
  ⟨⟨1008,1,337,96⟩,1⟩,
  ⟨⟨1023,1,539,0⟩,-1⟩
]
theorem eqRel4_0_valid : eqRel4_0.all (fun t => decide (t.rel.x = 1 ∧ RelValid t.rel)) = true := by decide
theorem eqRel4_0_sound : ∀ t ∈ eqRel4_0, t.rel.x = 1 ∧ RelValid t.rel :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp eqRel4_0_valid t ht)
def eulerCert4 : EulerCert := ⟨1,9,[288,720,15],
[eqRel4_0].flatten,
[(1,1),(53,-1),(80,-1),(196,-1),(337,1),(419,1),(515,1),(539,-1)]⟩

theorem eulerCert4_geom : EulerGeometryValid eulerCert4 := by decide
theorem eulerCert4_terms : EulerTermsValid eulerCert4 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro t ht
    simp only [eulerCert4, List.flatten_cons, List.flatten_nil, List.mem_append, List.not_mem_nil, or_false] at ht
    exact eqRel4_0_sound t ht
  · decide
end TopComb.Evasive.FiveBlocks
