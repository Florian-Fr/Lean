module

import TopComb.Index.LabelingComplex

/-! # Axiom audit of the library: labeling complexes and colorful faces

Prints the principal statements of `TopComb/Index/LabelingComplex.lean` and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/LabelingComplex.lean`. -/

#check TopComb.LabelingComplex.labelingComplex
/-- info: 'TopComb.LabelingComplex.labelingComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabelingComplex.labelingComplex

#check TopComb.LabelingComplex.exists_image_eq_univ_of_map
/-- info: 'TopComb.LabelingComplex.exists_image_eq_univ_of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LabelingComplex.exists_image_eq_univ_of_map
