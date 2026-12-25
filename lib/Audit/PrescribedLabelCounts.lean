module

import TopComb.FairDivision.PrescribedLabelCounts

/-! # Axiom audit of the library: several Sperner colorings of one subdivision

Prints the principal statements of `TopComb.FairDivision.PrescribedLabelCounts`
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`). -/

#check @TopComb.FairDivision.label_counts_of_sum_eq_barycenter

/-- info: 'TopComb.FairDivision.label_counts_of_sum_eq_barycenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.label_counts_of_sum_eq_barycenter

#check @TopComb.FairDivision.exists_face_label_counts

/-- info: 'TopComb.FairDivision.exists_face_label_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.exists_face_label_counts

#check @TopComb.FairDivision.exists_face_image_eq_univ

/-- info: 'TopComb.FairDivision.exists_face_image_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.exists_face_image_eq_univ

#check @TopComb.FairDivision.exists_face_label_counts_of_triangulation

/-- info: 'TopComb.FairDivision.exists_face_label_counts_of_triangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.exists_face_label_counts_of_triangulation
