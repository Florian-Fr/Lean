module

public import TopComb.Evasive.FourFifths.MarkedEulerCertBase

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def eqRel3_0 : List SignedRel := [
  ⟨⟨0,1,1,0⟩,1⟩,
  ⟨⟨3,1,19,0⟩,-1⟩,
  ⟨⟨12,1,19,16⟩,-1⟩,
  ⟨⟨15,1,53,0⟩,1⟩,
  ⟨⟨16,1,9,48⟩,-1⟩,
  ⟨⟨19,1,63,0⟩,1⟩,
  ⟨⟨28,1,131,0⟩,1⟩,
  ⟨⟨31,1,173,0⟩,-1⟩,
  ⟨⟨288,1,80,97⟩,-1⟩,
  ⟨⟨291,1,223,49⟩,1⟩,
  ⟨⟨300,1,223,65⟩,1⟩,
  ⟨⟨303,1,419,1⟩,-1⟩,
  ⟨⟨304,1,96,97⟩,1⟩,
  ⟨⟨307,1,243,49⟩,-1⟩,
  ⟨⟨316,1,431,1⟩,-1⟩,
  ⟨⟨319,1,459,1⟩,1⟩,
  ⟨⟨192,1,80,96⟩,-1⟩,
  ⟨⟨195,1,223,48⟩,1⟩,
  ⟨⟨204,1,223,64⟩,1⟩,
  ⟨⟨207,1,419,0⟩,-1⟩,
  ⟨⟨208,1,96,96⟩,1⟩,
  ⟨⟨211,1,243,48⟩,-1⟩,
  ⟨⟨220,1,431,0⟩,-1⟩,
  ⟨⟨223,1,459,0⟩,1⟩,
  ⟨⟨480,1,196,96⟩,1⟩,
  ⟨⟨483,1,311,48⟩,-1⟩,
  ⟨⟨492,1,311,64⟩,-1⟩,
  ⟨⟨495,1,515,0⟩,1⟩,
  ⟨⟨496,1,211,96⟩,-1⟩,
  ⟨⟨499,1,323,48⟩,1⟩,
  ⟨⟨508,1,487,112⟩,1⟩,
  ⟨⟨511,1,527,0⟩,-1⟩,
  ⟨⟨512,1,9,64⟩,-1⟩,
  ⟨⟨515,1,131,16⟩,1⟩,
  ⟨⟨524,1,63,16⟩,1⟩,
  ⟨⟨527,1,173,16⟩,-1⟩,
  ⟨⟨528,1,80,100⟩,1⟩,
  ⟨⟨531,1,344,32⟩,-1⟩,
  ⟨⟨540,1,344,28⟩,-1⟩,
  ⟨⟨543,1,419,4⟩,1⟩
]
theorem eqRel3_0_valid : eqRel3_0.all (fun t => decide (t.rel.x = 1 ∧ RelValid t.rel)) = true := by decide
theorem eqRel3_0_sound : ∀ t ∈ eqRel3_0, t.rel.x = 1 ∧ RelValid t.rel :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp eqRel3_0_valid t ht)

def eqRel3_1 : List SignedRel := [
  ⟨⟨800,1,96,113⟩,1⟩,
  ⟨⟨803,1,431,17⟩,-1⟩,
  ⟨⟨812,1,243,65⟩,-1⟩,
  ⟨⟨815,1,459,17⟩,1⟩,
  ⟨⟨816,1,196,99⟩,-1⟩,
  ⟨⟨819,1,448,97⟩,1⟩,
  ⟨⟨828,1,448,113⟩,1⟩,
  ⟨⟨831,1,515,3⟩,-1⟩,
  ⟨⟨704,1,96,112⟩,1⟩,
  ⟨⟨707,1,431,16⟩,-1⟩,
  ⟨⟨716,1,243,64⟩,-1⟩,
  ⟨⟨719,1,459,16⟩,1⟩,
  ⟨⟨720,1,196,98⟩,-1⟩,
  ⟨⟨723,1,448,96⟩,1⟩,
  ⟨⟨732,1,448,112⟩,1⟩,
  ⟨⟨735,1,515,2⟩,-1⟩,
  ⟨⟨992,1,211,112⟩,-1⟩,
  ⟨⟨995,1,487,96⟩,1⟩,
  ⟨⟨1004,1,323,64⟩,1⟩,
  ⟨⟨1007,1,527,16⟩,-1⟩,
  ⟨⟨1008,1,337,96⟩,1⟩,
  ⟨⟨1011,1,505,96⟩,-1⟩,
  ⟨⟨1020,1,505,112⟩,-1⟩,
  ⟨⟨1023,1,539,0⟩,1⟩
]
theorem eqRel3_1_valid : eqRel3_1.all (fun t => decide (t.rel.x = 1 ∧ RelValid t.rel)) = true := by decide
theorem eqRel3_1_sound : ∀ t ∈ eqRel3_1, t.rel.x = 1 ∧ RelValid t.rel :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp eqRel3_1_valid t ht)
def eulerCert3 : EulerCert := ⟨1,7,[512,192,288,16,12,3],
[eqRel3_0,eqRel3_1].flatten,
[(1,1),(9,-2),(19,-2),(53,1),(63,2),(80,-1),(96,4),(131,2),(173,-2),(196,-1),(211,-2),(223,4),(243,-4),(311,-2),(323,2),(337,1),(344,-2),(419,-1),(431,-4),(448,4),(459,4),(487,2),(505,-2),(515,-1),(527,-2),(539,1)]⟩

theorem eulerCert3_geom : EulerGeometryValid eulerCert3 := by decide
theorem eulerCert3_terms : EulerTermsValid eulerCert3 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro t ht
    simp only [eulerCert3, List.flatten_cons, List.flatten_nil, List.mem_append, List.not_mem_nil, or_false] at ht
    rcases ht with h0|h1
    · exact eqRel3_0_sound t h0
    · exact eqRel3_1_sound t h1
  · decide
end TopComb.Evasive.FiveBlocks
