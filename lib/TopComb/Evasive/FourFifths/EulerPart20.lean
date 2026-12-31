module

public import TopComb.Evasive.FourFifths.MarkedEulerCertBase

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def eqRel20_0 : List SignedRel := [
  ⟨⟨0,15,4,0⟩,1⟩,
  ⟨⟨1,15,14,0⟩,-1⟩,
  ⟨⟨34,15,79,2⟩,-1⟩,
  ⟨⟨35,15,95,2⟩,1⟩,
  ⟨⟨20,15,79,0⟩,-1⟩,
  ⟨⟨21,15,95,0⟩,1⟩,
  ⟨⟨54,15,195,0⟩,1⟩,
  ⟨⟨55,15,210,0⟩,-1⟩,
  ⟨⟨72,15,34,33⟩,-1⟩,
  ⟨⟨73,15,72,3⟩,1⟩,
  ⟨⟨106,15,236,5⟩,1⟩,
  ⟨⟨107,15,256,5⟩,-1⟩,
  ⟨⟨92,15,236,3⟩,1⟩,
  ⟨⟨93,15,256,3⟩,-1⟩,
  ⟨⟨126,15,316,0⟩,-1⟩,
  ⟨⟨127,15,328,0⟩,1⟩,
  ⟨⟨128,15,14,60⟩,-1⟩,
  ⟨⟨129,15,79,12⟩,1⟩,
  ⟨⟨162,15,95,62⟩,1⟩,
  ⟨⟨163,15,195,8⟩,-1⟩,
  ⟨⟨148,15,95,60⟩,1⟩,
  ⟨⟨149,15,195,6⟩,-1⟩,
  ⟨⟨182,15,210,60⟩,-1⟩,
  ⟨⟨183,15,336,0⟩,1⟩,
  ⟨⟨200,15,146,93⟩,1⟩,
  ⟨⟨201,15,352,31⟩,-1⟩,
  ⟨⟨234,15,436,2⟩,-1⟩,
  ⟨⟨235,15,447,2⟩,1⟩,
  ⟨⟨220,15,436,0⟩,-1⟩,
  ⟨⟨221,15,447,0⟩,1⟩,
  ⟨⟨254,15,486,0⟩,1⟩,
  ⟨⟨255,15,504,0⟩,-1⟩,
  ⟨⟨768,15,34,93⟩,-1⟩,
  ⟨⟨769,15,146,33⟩,1⟩,
  ⟨⟨802,15,236,92⟩,1⟩,
  ⟨⟨803,15,436,62⟩,-1⟩,
  ⟨⟨788,15,236,90⟩,1⟩,
  ⟨⟨789,15,436,60⟩,-1⟩,
  ⟨⟨822,15,316,60⟩,-1⟩,
  ⟨⟨823,15,486,60⟩,1⟩
]
theorem eqRel20_0_valid : eqRel20_0.all (fun t => decide (t.rel.x = 15 ∧ RelValid t.rel)) = true := by decide
theorem eqRel20_0_sound : ∀ t ∈ eqRel20_0, t.rel.x = 15 ∧ RelValid t.rel :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp eqRel20_0_valid t ht)

def eqRel20_1 : List SignedRel := [
  ⟨⟨840,15,60,33⟩,1⟩,
  ⟨⟨841,15,188,33⟩,-1⟩,
  ⟨⟨874,15,428,35⟩,-1⟩,
  ⟨⟨875,15,476,35⟩,1⟩,
  ⟨⟨860,15,428,33⟩,-1⟩,
  ⟨⟨861,15,476,33⟩,1⟩,
  ⟨⟨894,15,524,33⟩,1⟩,
  ⟨⟨895,15,536,3⟩,-1⟩,
  ⟨⟨896,15,72,90⟩,1⟩,
  ⟨⟨897,15,352,18⟩,-1⟩,
  ⟨⟨930,15,256,92⟩,-1⟩,
  ⟨⟨931,15,447,62⟩,1⟩,
  ⟨⟨916,15,256,90⟩,-1⟩,
  ⟨⟨917,15,447,60⟩,1⟩,
  ⟨⟨950,15,328,60⟩,1⟩,
  ⟨⟨951,15,504,60⟩,-1⟩,
  ⟨⟨968,15,188,93⟩,-1⟩,
  ⟨⟨969,15,428,45⟩,1⟩,
  ⟨⟨1002,15,476,95⟩,1⟩,
  ⟨⟨1003,15,524,41⟩,-1⟩,
  ⟨⟨988,15,476,93⟩,1⟩,
  ⟨⟨989,15,524,39⟩,-1⟩,
  ⟨⟨1022,15,536,90⟩,-1⟩,
  ⟨⟨1023,15,542,0⟩,1⟩
]
theorem eqRel20_1_valid : eqRel20_1.all (fun t => decide (t.rel.x = 15 ∧ RelValid t.rel)) = true := by decide
theorem eqRel20_1_sound : ∀ t ∈ eqRel20_1, t.rel.x = 15 ∧ RelValid t.rel :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp eqRel20_1_valid t ht)
def eulerCert20 : EulerCert := ⟨15,26,[768,128,72,20,34,1],
[eqRel20_0,eqRel20_1].flatten,
[(4,1),(14,-2),(34,-2),(60,1),(72,2),(79,-1),(95,4),(146,2),(188,-2),(195,-1),(210,-2),(236,4),(256,-4),(316,-2),(328,2),(336,1),(352,-2),(428,-1),(436,-4),(447,4),(476,4),(486,2),(504,-2),(524,-1),(536,-2),(542,1)]⟩

theorem eulerCert20_geom : EulerGeometryValid eulerCert20 := by decide
theorem eulerCert20_terms : EulerTermsValid eulerCert20 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro t ht
    simp only [eulerCert20, List.flatten_cons, List.flatten_nil, List.mem_append, List.not_mem_nil, or_false] at ht
    rcases ht with h0|h1
    · exact eqRel20_0_sound t h0
    · exact eqRel20_1_sound t h1
  · decide
end TopComb.Evasive.FiveBlocks
