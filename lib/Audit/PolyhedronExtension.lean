module

import TopComb.Dimension.PolyhedronExtension
import TopComb.Dimension.SectionExtension

/-! # Axiom audit of the library: extension of maps into connected compact polyhedra

Prints the statements on extending maps from closed subsets of paracompact Hausdorff spaces of
covering dimension at most `n` into `(n - 1)`-connected compact polyhedra, and on extending cross
sections of bundles with such fibers (Lemmas II.9.1 and II.9.2 of Bredon's *Introduction to Compact
Transformation Groups*), and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/PolyhedronExtension.lean`. -/

#check TopComb.exists_extension_of_hasCoveringDimLE
/-- info: 'TopComb.exists_extension_of_hasCoveringDimLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_of_hasCoveringDimLE

#check TopComb.exists_extension_of_hasCoveringDimLE_of_homeomorph
/-- info: 'TopComb.exists_extension_of_hasCoveringDimLE_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_of_hasCoveringDimLE_of_homeomorph

#check TopComb.sectionDomain
/-- info: 'TopComb.sectionDomain' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionDomain

#check TopComb.sectionDomain_eq_iUnion
/-- info: 'TopComb.sectionDomain_eq_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionDomain_eq_iUnion

#check TopComb.locallyFinite_sectionDomain_pieces
/-- info: 'TopComb.locallyFinite_sectionDomain_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyFinite_sectionDomain_pieces

#check TopComb.isClosed_sectionDomain
/-- info: 'TopComb.isClosed_sectionDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_sectionDomain

#check TopComb.subset_sectionDomain
/-- info: 'TopComb.subset_sectionDomain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subset_sectionDomain

#check TopComb.sectionDomain_mono
/-- info: 'TopComb.sectionDomain_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionDomain_mono

#check TopComb.sectionDomain_insert
/-- info: 'TopComb.sectionDomain_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionDomain_insert

#check TopComb.exists_section_extension_of_locallyFinite
/-- info: 'TopComb.exists_section_extension_of_locallyFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_extension_of_locallyFinite

#check TopComb.exists_section_extension_of_hasCoveringDimLE
/-- info: 'TopComb.exists_section_extension_of_hasCoveringDimLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_extension_of_hasCoveringDimLE

#check TopComb.exists_extension_of_locallyFinite
/-- info: 'TopComb.exists_extension_of_locallyFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_of_locallyFinite

#check TopComb.exists_locallyFinite_isClosed_cover
/-- info: 'TopComb.exists_locallyFinite_isClosed_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_locallyFinite_isClosed_cover
