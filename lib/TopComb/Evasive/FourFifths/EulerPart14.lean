module

public import TopComb.Evasive.FourFifths.MarkedEulerCertBase

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def eqRel14_0 : List SignedRel := [
  ⟨⟨0,7,3,0⟩,1⟩,
  ⟨⟨3,7,23,0⟩,-1⟩,
  ⟨⟨12,7,31,16⟩,-1⟩,
  ⟨⟨15,7,57,0⟩,1⟩,
  ⟨⟨16,7,11,48⟩,-1⟩,
  ⟨⟨19,7,65,0⟩,1⟩,
  ⟨⟨28,7,135,0⟩,1⟩,
  ⟨⟨31,7,177,0⟩,-1⟩,
  ⟨⟨288,7,82,97⟩,-1⟩,
  ⟨⟨291,7,225,49⟩,1⟩,
  ⟨⟨300,7,237,65⟩,1⟩,
  ⟨⟨303,7,423,1⟩,-1⟩,
  ⟨⟨304,7,98,97⟩,1⟩,
  ⟨⟨307,7,245,49⟩,-1⟩,
  ⟨⟨316,7,434,1⟩,-1⟩,
  ⟨⟨319,7,463,1⟩,1⟩,
  ⟨⟨192,7,82,96⟩,-1⟩,
  ⟨⟨195,7,225,48⟩,1⟩,
  ⟨⟨204,7,237,64⟩,1⟩,
  ⟨⟨207,7,423,0⟩,-1⟩,
  ⟨⟨208,7,98,96⟩,1⟩,
  ⟨⟨211,7,245,48⟩,-1⟩,
  ⟨⟨220,7,434,0⟩,-1⟩,
  ⟨⟨223,7,463,0⟩,1⟩,
  ⟨⟨480,7,198,96⟩,1⟩,
  ⟨⟨483,7,313,48⟩,-1⟩,
  ⟨⟨492,7,317,64⟩,-1⟩,
  ⟨⟨495,7,519,0⟩,1⟩,
  ⟨⟨496,7,213,96⟩,-1⟩,
  ⟨⟨499,7,325,48⟩,1⟩,
  ⟨⟨508,7,493,112⟩,1⟩,
  ⟨⟨511,7,529,0⟩,-1⟩,
  ⟨⟨512,7,15,64⟩,-1⟩,
  ⟨⟨515,7,143,16⟩,1⟩,
  ⟨⟨524,7,71,16⟩,1⟩,
  ⟨⟨527,7,185,16⟩,-1⟩,
  ⟨⟨528,7,83,104⟩,1⟩,
  ⟨⟨531,7,348,32⟩,-1⟩,
  ⟨⟨540,7,351,28⟩,-1⟩,
  ⟨⟨543,7,425,8⟩,1⟩
]
theorem eqRel14_0_valid : eqRel14_0.all (fun t => decide (t.rel.x = 7 ∧ RelValid t.rel)) = true := by decide
theorem eqRel14_0_sound : ∀ t ∈ eqRel14_0, t.rel.x = 7 ∧ RelValid t.rel :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp eqRel14_0_valid t ht)

def eqRel14_1 : List SignedRel := [
  ⟨⟨800,7,103,113⟩,1⟩,
  ⟨⟨803,7,435,75⟩,-1⟩,
  ⟨⟨812,7,257,65⟩,-1⟩,
  ⟨⟨815,7,473,17⟩,1⟩,
  ⟨⟨816,7,199,99⟩,-1⟩,
  ⟨⟨819,7,450,97⟩,1⟩,
  ⟨⟨828,7,455,113⟩,1⟩,
  ⟨⟨831,7,521,3⟩,-1⟩,
  ⟨⟨704,7,103,112⟩,1⟩,
  ⟨⟨707,7,435,74⟩,-1⟩,
  ⟨⟨716,7,257,64⟩,-1⟩,
  ⟨⟨719,7,473,16⟩,1⟩,
  ⟨⟨720,7,199,98⟩,-1⟩,
  ⟨⟨723,7,450,96⟩,1⟩,
  ⟨⟨732,7,455,112⟩,1⟩,
  ⟨⟨735,7,521,2⟩,-1⟩,
  ⟨⟨992,7,217,112⟩,-1⟩,
  ⟨⟨995,7,489,96⟩,1⟩,
  ⟨⟨1004,7,329,64⟩,1⟩,
  ⟨⟨1007,7,535,16⟩,-1⟩,
  ⟨⟨1008,7,339,96⟩,1⟩,
  ⟨⟨1011,7,507,96⟩,-1⟩,
  ⟨⟨1020,7,511,112⟩,-1⟩,
  ⟨⟨1023,7,541,0⟩,1⟩
]
theorem eqRel14_1_valid : eqRel14_1.all (fun t => decide (t.rel.x = 7 ∧ RelValid t.rel)) = true := by decide
theorem eqRel14_1_sound : ∀ t ∈ eqRel14_1, t.rel.x = 7 ∧ RelValid t.rel :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp eqRel14_1_valid t ht)
def eulerCert14 : EulerCert := ⟨7,7,[512,192,288,16,12,3],
[eqRel14_0,eqRel14_1].flatten,
[(3,1),(11,-1),(15,-1),(23,-1),(31,-1),(57,1),(65,1),(71,1),(82,-2),(83,1),(98,2),(103,2),(135,1),(143,1),(177,-1),(185,-1),(198,1),(199,-2),(213,-1),(217,-1),(225,2),(237,2),(245,-2),(257,-2),(313,-1),(317,-1),(325,1),(329,1),(339,1),(348,-1),(351,-1),(423,-2),(425,1),(434,-2),(435,-2),(450,2),(455,2),(463,2),(473,2),(489,1),(493,1),(507,-1),(511,-1),(519,1),(521,-2),(529,-1),(535,-1),(541,1)]⟩

theorem eulerCert14_geom : EulerGeometryValid eulerCert14 := by decide
theorem eulerCert14_terms : EulerTermsValid eulerCert14 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro t ht
    simp only [eulerCert14, List.flatten_cons, List.flatten_nil, List.mem_append, List.not_mem_nil, or_false] at ht
    rcases ht with h0|h1
    · exact eqRel14_0_sound t h0
    · exact eqRel14_1_sound t h1
  · decide
end TopComb.Evasive.FiveBlocks
