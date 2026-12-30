module

import TopComb.Computability.BinaryIntegers
import TopComb.Computability.VectorsAndDeterminants
import TopComb.PolytopeSections.CandidateHyperplanes
import TopComb.PolytopeSections.OptimalFaceCounts
import TopComb.PolytopeSections.SectionFaceCounts
import TopComb.PolytopeSections.SignRepresentatives
import TopComb.PolytopeSections.WeightedFaceSums

/-! # Axiom audit: polynomial time algorithms for hyperplane sections of polytopes -/

#check @TopComb.Computability.computableInPolyTime_mkRat
/--
info: 'TopComb.Computability.computableInPolyTime_mkRat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Computability.computableInPolyTime_mkRat

#check @TopComb.Computability.computableInPolyTime_det
/--
info: 'TopComb.Computability.computableInPolyTime_det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Computability.computableInPolyTime_det

#check @TopComb.Computability.optimum_spec
/--
info: 'TopComb.Computability.optimum_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Computability.optimum_spec

#check @TopComb.PolytopeSections.exists_mem_signCandidates
/--
info: 'TopComb.PolytopeSections.exists_mem_signCandidates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_mem_signCandidates

#check @TopComb.PolytopeSections.computableInPolyTime_signCandidates
/--
info: 'TopComb.PolytopeSections.computableInPolyTime_signCandidates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.computableInPolyTime_signCandidates

#check @TopComb.PolytopeSections.faceCount_section
/--
info: 'TopComb.PolytopeSections.faceCount_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.faceCount_section

#check @TopComb.PolytopeSections.faceCount_halfspace
/--
info: 'TopComb.PolytopeSections.faceCount_halfspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.faceCount_halfspace

#check @TopComb.PolytopeSections.exists_mem_candidates
/--
info: 'TopComb.PolytopeSections.exists_mem_candidates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_mem_candidates

#check @TopComb.PolytopeSections.hasDim_iff
/--
info: 'TopComb.PolytopeSections.hasDim_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.hasDim_iff

#check @TopComb.PolytopeSections.computableInPolyTime_faceLists
/--
info: 'TopComb.PolytopeSections.computableInPolyTime_faceLists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.computableInPolyTime_faceLists

#check @TopComb.PolytopeSections.exists_polyTime_max_faceCount_section
/--
info: 'TopComb.PolytopeSections.exists_polyTime_max_faceCount_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_polyTime_max_faceCount_section

#check @TopComb.PolytopeSections.exists_polyTime_max_faceCount_halfspace
/--
info: 'TopComb.PolytopeSections.exists_polyTime_max_faceCount_halfspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_polyTime_max_faceCount_halfspace

#check @TopComb.PolytopeSections.exists_faceWeight_eq
/--
info: 'TopComb.PolytopeSections.exists_faceWeight_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_faceWeight_eq

#check @TopComb.PolytopeSections.exists_polyTime_max_faceWeight
/--
info: 'TopComb.PolytopeSections.exists_polyTime_max_faceWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_polyTime_max_faceWeight

#check @TopComb.PolytopeSections.exists_polyTime_min_faceWeight
/--
info: 'TopComb.PolytopeSections.exists_polyTime_min_faceWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeSections.exists_polyTime_min_faceWeight
