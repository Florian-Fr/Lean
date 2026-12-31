module

public import TopComb.Evasive.FourFifths.ArcPart0
public import TopComb.Evasive.FourFifths.ArcPart1
public import TopComb.Evasive.FourFifths.ArcPart2
public import TopComb.Evasive.FourFifths.ArcPart3
public import TopComb.Evasive.FourFifths.ArcPart4
public import TopComb.Evasive.FourFifths.ArcPart5

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def arcCertificates : List ArcCert := [arcPart0,arcPart1,arcPart2,arcPart3,arcPart4,arcPart5].flatten
theorem arcCertificates_valid : arcCertificates.all (fun c => decide (ArcValid c)) = true := by
  simp only [arcCertificates, List.flatten_cons, List.flatten_nil, List.all_append,
    arcPart0_valid, arcPart1_valid, arcPart2_valid, arcPart3_valid, arcPart4_valid, arcPart5_valid,
    Bool.and_self, List.all_nil]

def arcs : List (Fin 544 × Fin 544) := arcCertificates.map (fun c => (c.i,c.t))
theorem arcs_sound {v : Value} (h : MarkedAxioms v) :
    ∀ a ∈ arcs, assignment v a.1 = true → assignment v a.2 = true := by
  intro a ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.1 ha
  exact ArcValid.sound h (arcValid_of_all arcCertificates_valid c hc)

structure BoundaryCert where
  i : Fin 544
  val : Bool
  kind : Bool
  j : Fin 5

def BoundaryValid (c : BoundaryCert) : Prop :=
  if c.val then
    if c.kind then c.j ∈ marks (rep c.i).2 ∧ neighbors (graph (rep c.i).1) c.j = Finset.univ.erase c.j
    else marks (rep c.i).2 = Finset.univ
  else if c.kind then c.j ∉ marks (rep c.i).2 ∧ neighbors (graph (rep c.i).1) c.j = ∅
    else marks (rep c.i).2 = ∅
instance (c : BoundaryCert) : Decidable (BoundaryValid c) := by unfold BoundaryValid; infer_instance

theorem BoundaryValid.sound {v : Value} (h : MarkedAxioms v) {c : BoundaryCert}
    (hc : BoundaryValid c) : assignment v c.i = c.val := by
  unfold BoundaryValid at hc
  rcases hv : c.val with _ | _
  · rcases hk : c.kind with _ | _
    · simp [hv, hk] at hc
      exact stateVal_zero_empty h _ hc
    · simp [hv, hk] at hc
      exact stateVal_zero_iso h _ _ hc.1 hc.2
  · rcases hk : c.kind with _ | _
    · simp [hv, hk] at hc
      exact stateVal_one_full h _ hc
    · simp [hv, hk] at hc
      exact stateVal_one_univ h _ _ hc.1 hc.2

def onesCert : List BoundaryCert := [
 ⟨5,true,false,0⟩,
 ⟨17,true,false,0⟩,
 ⟨35,true,false,0⟩,
 ⟨51,true,false,0⟩,
 ⟨53,true,true,0⟩,
 ⟨55,true,true,0⟩,
 ⟨57,true,true,0⟩,
 ⟨59,true,true,0⟩,
 ⟨61,true,false,0⟩,
 ⟨73,true,false,0⟩,
 ⟨85,true,false,0⟩,
 ⟨105,true,false,0⟩,
 ⟨129,true,false,0⟩,
 ⟨147,true,false,0⟩,
 ⟨171,true,false,0⟩,
 ⟨173,true,true,0⟩,
 ⟨175,true,true,0⟩,
 ⟨177,true,true,0⟩,
 ⟨179,true,true,0⟩,
 ⟨181,true,true,0⟩,
 ⟨183,true,true,0⟩,
 ⟨185,true,true,0⟩,
 ⟨187,true,true,0⟩,
 ⟨189,true,false,0⟩,
 ⟨201,true,false,0⟩,
 ⟨219,true,false,0⟩,
 ⟨239,true,false,0⟩,
 ⟨259,true,false,0⟩,
 ⟨283,true,false,0⟩,
 ⟨285,true,true,0⟩,
 ⟨287,true,true,0⟩,
 ⟨289,true,true,0⟩,
 ⟨291,true,true,0⟩,
 ⟨293,true,true,0⟩,
 ⟨295,true,true,0⟩,
 ⟨297,true,true,0⟩,
 ⟨299,true,true,0⟩,
 ⟨301,true,true,0⟩,
 ⟨303,true,true,0⟩,
 ⟨305,true,true,0⟩,
 ⟨307,true,false,0⟩,
 ⟨319,true,false,0⟩,
 ⟨321,true,true,0⟩,
 ⟨322,true,true,0⟩,
 ⟨324,true,true,0⟩,
 ⟨325,true,true,0⟩,
 ⟨327,true,true,0⟩,
 ⟨328,true,true,0⟩,
 ⟨330,true,true,0⟩,
 ⟨331,true,false,0⟩,
 ⟨341,true,false,0⟩,
 ⟨353,true,false,0⟩,
 ⟨377,true,false,0⟩,
 ⟨401,true,false,0⟩,
 ⟨403,true,true,0⟩,
 ⟨405,true,true,0⟩,
 ⟨407,true,true,0⟩,
 ⟨409,true,true,0⟩,
 ⟨411,true,true,0⟩,
 ⟨413,true,true,0⟩,
 ⟨415,true,true,0⟩,
 ⟨417,true,false,0⟩,
 ⟨419,true,true,0⟩,
 ⟨421,true,true,0⟩,
 ⟨423,true,true,0⟩,
 ⟨425,true,true,0⟩,
 ⟨427,true,true,0⟩,
 ⟨429,true,false,0⟩,
 ⟨437,true,false,0⟩,
 ⟨457,true,false,0⟩,
 ⟨459,true,true,0⟩,
 ⟨461,true,true,0⟩,
 ⟨463,true,true,0⟩,
 ⟨465,true,true,0⟩,
 ⟨467,true,true,0⟩,
 ⟨469,true,true,0⟩,
 ⟨471,true,true,0⟩,
 ⟨473,true,true,0⟩,
 ⟨475,true,true,0⟩,
 ⟨477,true,false,0⟩,
 ⟨495,true,false,0⟩,
 ⟨497,true,true,0⟩,
 ⟨498,true,true,0⟩,
 ⟨500,true,true,0⟩,
 ⟨501,true,true,0⟩,
 ⟨503,true,true,0⟩,
 ⟨504,true,true,0⟩,
 ⟨506,true,true,0⟩,
 ⟨507,true,true,0⟩,
 ⟨509,true,true,0⟩,
 ⟨510,true,true,0⟩,
 ⟨512,true,true,0⟩,
 ⟨513,true,false,0⟩,
 ⟨515,true,true,0⟩,
 ⟨517,true,true,0⟩,
 ⟨519,true,true,0⟩,
 ⟨521,true,true,0⟩,
 ⟨523,true,true,0⟩,
 ⟨525,true,false,0⟩,
 ⟨527,true,true,0⟩,
 ⟨528,true,true,0⟩,
 ⟨529,true,true,0⟩,
 ⟨531,true,true,0⟩,
 ⟨532,true,true,0⟩,
 ⟨533,true,true,0⟩,
 ⟨535,true,true,0⟩,
 ⟨536,true,true,0⟩,
 ⟨537,true,false,0⟩,
 ⟨539,true,true,0⟩,
 ⟨540,true,true,0⟩,
 ⟨541,true,true,0⟩,
 ⟨542,true,true,0⟩,
 ⟨543,true,false,0⟩
]
def ones : List (Fin 544) := onesCert.map BoundaryCert.i
theorem onesCert_valid : onesCert.all (fun c => decide (BoundaryValid c)) = true := by decide
theorem onesCert_val : onesCert.all (fun c => c.val == true) = true := by decide
theorem ones_sound {v : Value} (h : MarkedAxioms v) : ∀ i ∈ ones, assignment v i = true := by
  intro i hi
  obtain ⟨c,hc,rfl⟩ := List.mem_map.1 hi
  have hvalid : BoundaryValid c := of_decide_eq_true (List.all_eq_true.mp onesCert_valid c hc)
  have hv : c.val = true := by simpa using List.all_eq_true.mp onesCert_val c hc
  rw [← hv]
  exact BoundaryValid.sound h hvalid
def zerosCert : List BoundaryCert := [
 ⟨0,false,false,0⟩,
 ⟨1,false,true,1⟩,
 ⟨2,false,true,2⟩,
 ⟨3,false,true,3⟩,
 ⟨4,false,true,4⟩,
 ⟨6,false,false,0⟩,
 ⟨7,false,true,2⟩,
 ⟨8,false,true,2⟩,
 ⟨9,false,true,3⟩,
 ⟨10,false,true,3⟩,
 ⟨11,false,true,3⟩,
 ⟨12,false,true,4⟩,
 ⟨13,false,true,4⟩,
 ⟨14,false,true,4⟩,
 ⟨18,false,false,0⟩,
 ⟨19,false,true,3⟩,
 ⟨20,false,true,3⟩,
 ⟨21,false,true,3⟩,
 ⟨22,false,true,3⟩,
 ⟨23,false,true,3⟩,
 ⟨24,false,true,4⟩,
 ⟨25,false,true,4⟩,
 ⟨26,false,true,4⟩,
 ⟨27,false,true,4⟩,
 ⟨28,false,true,4⟩,
 ⟨29,false,true,4⟩,
 ⟨36,false,false,0⟩,
 ⟨37,false,true,4⟩,
 ⟨38,false,true,4⟩,
 ⟨39,false,true,4⟩,
 ⟨40,false,true,4⟩,
 ⟨41,false,true,4⟩,
 ⟨42,false,true,4⟩,
 ⟨43,false,true,4⟩,
 ⟨52,false,false,0⟩,
 ⟨62,false,false,0⟩,
 ⟨63,false,true,3⟩,
 ⟨64,false,true,3⟩,
 ⟨65,false,true,3⟩,
 ⟨66,false,true,4⟩,
 ⟨67,false,true,4⟩,
 ⟨68,false,true,4⟩,
 ⟨69,false,true,4⟩,
 ⟨74,false,false,0⟩,
 ⟨75,false,true,4⟩,
 ⟨76,false,true,4⟩,
 ⟨77,false,true,4⟩,
 ⟨78,false,true,4⟩,
 ⟨79,false,true,4⟩,
 ⟨86,false,false,0⟩,
 ⟨87,false,true,4⟩,
 ⟨88,false,true,4⟩,
 ⟨89,false,true,4⟩,
 ⟨90,false,true,4⟩,
 ⟨91,false,true,4⟩,
 ⟨92,false,true,4⟩,
 ⟨93,false,true,4⟩,
 ⟨94,false,true,4⟩,
 ⟨95,false,true,4⟩,
 ⟨106,false,false,0⟩,
 ⟨107,false,true,4⟩,
 ⟨108,false,true,4⟩,
 ⟨109,false,true,4⟩,
 ⟨110,false,true,4⟩,
 ⟨111,false,true,4⟩,
 ⟨112,false,true,4⟩,
 ⟨113,false,true,4⟩,
 ⟨114,false,true,4⟩,
 ⟨115,false,true,4⟩,
 ⟨116,false,true,4⟩,
 ⟨117,false,true,4⟩,
 ⟨130,false,false,0⟩,
 ⟨148,false,false,0⟩,
 ⟨172,false,false,0⟩,
 ⟨190,false,false,0⟩,
 ⟨191,false,true,4⟩,
 ⟨192,false,true,4⟩,
 ⟨193,false,true,4⟩,
 ⟨194,false,true,4⟩,
 ⟨195,false,true,4⟩,
 ⟨202,false,false,0⟩,
 ⟨203,false,true,4⟩,
 ⟨204,false,true,4⟩,
 ⟨205,false,true,4⟩,
 ⟨206,false,true,4⟩,
 ⟨207,false,true,4⟩,
 ⟨208,false,true,4⟩,
 ⟨209,false,true,4⟩,
 ⟨210,false,true,4⟩,
 ⟨220,false,false,0⟩,
 ⟨240,false,false,0⟩,
 ⟨260,false,false,0⟩,
 ⟨284,false,false,0⟩,
 ⟨308,false,false,0⟩,
 ⟨320,false,false,0⟩,
 ⟨332,false,false,0⟩,
 ⟨333,false,true,4⟩,
 ⟨334,false,true,4⟩,
 ⟨335,false,true,4⟩,
 ⟨336,false,true,4⟩,
 ⟨342,false,false,0⟩,
 ⟨354,false,false,0⟩,
 ⟨378,false,false,0⟩,
 ⟨402,false,false,0⟩,
 ⟨418,false,false,0⟩,
 ⟨430,false,false,0⟩,
 ⟨438,false,false,0⟩,
 ⟨458,false,false,0⟩,
 ⟨478,false,false,0⟩,
 ⟨496,false,false,0⟩,
 ⟨514,false,false,0⟩,
 ⟨526,false,false,0⟩,
 ⟨538,false,false,0⟩
]
def zeros : List (Fin 544) := zerosCert.map BoundaryCert.i
theorem zerosCert_valid : zerosCert.all (fun c => decide (BoundaryValid c)) = true := by decide
theorem zerosCert_val : zerosCert.all (fun c => c.val == false) = true := by decide
theorem zeros_sound {v : Value} (h : MarkedAxioms v) : ∀ i ∈ zeros, assignment v i = false := by
  intro i hi
  obtain ⟨c,hc,rfl⟩ := List.mem_map.1 hi
  have hvalid : BoundaryValid c := of_decide_eq_true (List.all_eq_true.mp zerosCert_valid c hc)
  have hv : c.val = false := by simpa using List.all_eq_true.mp zerosCert_val c hc
  rw [← hv]
  exact BoundaryValid.sound h hvalid
end TopComb.Evasive.FiveBlocks
