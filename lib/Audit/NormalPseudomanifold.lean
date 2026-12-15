module

import TopComb.Combinatorics.Pseudomanifold.Normal

/-! # Axiom audit of the library: normal pseudomanifolds

Prints the principal statements of `TopComb/Combinatorics/Pseudomanifold/Normal.lean` (normal
pseudomanifolds in the sense of arXiv:1602.04131, Section 6, and their vertex links) and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/NormalPseudomanifold.lean`. The file imports only the
module of the results it checks, not the root `TopComb`. -/

#check TopComb.Pseudomanifold.IsNormalPseudomanifold

#check TopComb.Pseudomanifold.incidentFacets_link_singleton
/-- info: 'TopComb.Pseudomanifold.incidentFacets_link_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.incidentFacets_link_singleton

#check TopComb.Pseudomanifold.IsNormalPseudomanifold.link_singleton
/-- info: 'TopComb.Pseudomanifold.IsNormalPseudomanifold.link_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.IsNormalPseudomanifold.link_singleton
