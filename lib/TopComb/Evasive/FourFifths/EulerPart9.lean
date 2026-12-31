module

public import TopComb.Evasive.FourFifths.MarkedEulerCertBase

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def eqRel9_0 : List SignedRel := [
  ⟨⟨0,3,2,0⟩,1⟩,
  ⟨⟨1,3,8,0⟩,-1⟩,
  ⟨⟨18,3,22,30⟩,-1⟩,
  ⟨⟨19,3,64,0⟩,1⟩,
  ⟨⟨68,3,76,5⟩,-1⟩,
  ⟨⟨69,3,88,5⟩,1⟩,
  ⟨⟨86,3,222,1⟩,1⟩,
  ⟨⟨87,3,242,1⟩,-1⟩,
  ⟨⟨40,3,76,4⟩,-1⟩,
  ⟨⟨41,3,88,4⟩,1⟩,
  ⟨⟨58,3,222,0⟩,1⟩,
  ⟨⟨59,3,242,0⟩,-1⟩,
  ⟨⟨108,3,192,4⟩,1⟩,
  ⟨⟨109,3,204,4⟩,-1⟩,
  ⟨⟨126,3,310,0⟩,-1⟩,
  ⟨⟨127,3,322,0⟩,1⟩,
  ⟨⟨384,3,30,90⟩,-1⟩,
  ⟨⟨385,3,134,30⟩,1⟩,
  ⟨⟨402,3,56,30⟩,1⟩,
  ⟨⟨403,3,176,30⟩,-1⟩,
  ⟨⟨452,3,234,95⟩,1⟩,
  ⟨⟨453,3,433,31⟩,-1⟩,
  ⟨⟨470,3,422,31⟩,-1⟩,
  ⟨⟨471,3,462,31⟩,1⟩,
  ⟨⟨424,3,234,94⟩,1⟩,
  ⟨⟨425,3,433,30⟩,-1⟩,
  ⟨⟨442,3,422,30⟩,-1⟩,
  ⟨⟨443,3,462,30⟩,1⟩,
  ⟨⟨492,3,314,64⟩,-1⟩,
  ⟨⟨493,3,484,64⟩,1⟩,
  ⟨⟨510,3,518,30⟩,1⟩,
  ⟨⟨511,3,528,0⟩,-1⟩,
  ⟨⟨512,3,12,64⟩,-1⟩,
  ⟨⟨513,3,77,34⟩,1⟩,
  ⟨⟨530,3,142,90⟩,1⟩,
  ⟨⟨531,3,346,32⟩,-1⟩,
  ⟨⟨580,3,93,65⟩,1⟩,
  ⟨⟨581,3,193,11⟩,-1⟩,
  ⟨⟨598,3,432,5⟩,-1⟩,
  ⟨⟨599,3,440,5⟩,1⟩
]
theorem eqRel9_0_valid : eqRel9_0.all (fun t => decide (t.rel.x = 3 ∧ RelValid t.rel)) = true := by decide
theorem eqRel9_0_sound : ∀ t ∈ eqRel9_0, t.rel.x = 3 ∧ RelValid t.rel :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp eqRel9_0_valid t ht)

def eqRel9_1 : List SignedRel := [
  ⟨⟨552,3,93,64⟩,1⟩,
  ⟨⟨553,3,193,10⟩,-1⟩,
  ⟨⟨570,3,432,4⟩,-1⟩,
  ⟨⟨571,3,440,4⟩,1⟩,
  ⟨⟨620,3,208,64⟩,-1⟩,
  ⟨⟨621,3,334,4⟩,1⟩,
  ⟨⟨638,3,480,4⟩,1⟩,
  ⟨⟨639,3,498,4⟩,-1⟩,
  ⟨⟨896,3,70,90⟩,1⟩,
  ⟨⟨897,3,350,18⟩,-1⟩,
  ⟨⟨914,3,184,90⟩,-1⟩,
  ⟨⟨915,3,424,60⟩,1⟩,
  ⟨⟨964,3,254,95⟩,-1⟩,
  ⟨⟨965,3,445,65⟩,1⟩,
  ⟨⟨982,3,472,91⟩,1⟩,
  ⟨⟨983,3,520,37⟩,-1⟩,
  ⟨⟨936,3,254,94⟩,-1⟩,
  ⟨⟨937,3,445,64⟩,1⟩,
  ⟨⟨954,3,472,90⟩,1⟩,
  ⟨⟨955,3,520,36⟩,-1⟩,
  ⟨⟨1004,3,326,64⟩,1⟩,
  ⟨⟨1005,3,502,64⟩,-1⟩,
  ⟨⟨1022,3,534,90⟩,-1⟩,
  ⟨⟨1023,3,540,0⟩,1⟩
]
theorem eqRel9_1_valid : eqRel9_1.all (fun t => decide (t.rel.x = 3 ∧ RelValid t.rel)) = true := by decide
theorem eqRel9_1_sound : ∀ t ∈ eqRel9_1, t.rel.x = 3 ∧ RelValid t.rel :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp eqRel9_1_valid t ht)
def eulerCert9 : EulerCert := ⟨3,25,[512,384,40,68,18,1],
[eqRel9_0,eqRel9_1].flatten,
[(2,1),(8,-1),(12,-1),(22,-1),(30,-1),(56,1),(64,1),(70,1),(76,-2),(77,1),(88,2),(93,2),(134,1),(142,1),(176,-1),(184,-1),(192,1),(193,-2),(204,-1),(208,-1),(222,2),(234,2),(242,-2),(254,-2),(310,-1),(314,-1),(322,1),(326,1),(334,1),(346,-1),(350,-1),(422,-2),(424,1),(432,-2),(433,-2),(440,2),(445,2),(462,2),(472,2),(480,1),(484,1),(498,-1),(502,-1),(518,1),(520,-2),(528,-1),(534,-1),(540,1)]⟩

theorem eulerCert9_geom : EulerGeometryValid eulerCert9 := by decide
theorem eulerCert9_terms : EulerTermsValid eulerCert9 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro t ht
    simp only [eulerCert9, List.flatten_cons, List.flatten_nil, List.mem_append, List.not_mem_nil, or_false] at ht
    rcases ht with h0|h1
    · exact eqRel9_0_sound t h0
    · exact eqRel9_1_sound t h1
  · decide
end TopComb.Evasive.FiveBlocks
