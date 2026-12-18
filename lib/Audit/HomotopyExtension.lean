module

import TopComb.Homotopy.RelativeExtension
import TopComb.Homotopy.BorsukExtension

/-! # Axiom audit of the library: extension of maps into connected spaces and polyhedra

Prints the statements on extending maps over simplicial complexes into `(n - 1)`-connected spaces
and Borsuk's homotopy extension theorem for compact polyhedra, used in the proof of Lemma II.9.1
of Bredon's *Introduction to Compact Transformation Groups*, and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/HomotopyExtension.lean`. -/

#check TopComb.HomotopyExtension.support_nonempty
/-- info: 'TopComb.HomotopyExtension.support_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.support_nonempty

#check TopComb.HomotopyExtension.supportSubcomplex
/-- info: 'TopComb.HomotopyExtension.supportSubcomplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.supportSubcomplex

#check TopComb.HomotopyExtension.coe_supportSubcomplex
/-- info: 'TopComb.HomotopyExtension.coe_supportSubcomplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.coe_supportSubcomplex

#check TopComb.HomotopyExtension.exists_extension_of_isConnBelow_of_linearOrder
/-- info: 'TopComb.HomotopyExtension.exists_extension_of_isConnBelow_of_linearOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.exists_extension_of_isConnBelow_of_linearOrder

#check TopComb.HomotopyExtension.exists_extension_of_isConnBelow_of_card_le
/-- info: 'TopComb.HomotopyExtension.exists_extension_of_isConnBelow_of_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.exists_extension_of_isConnBelow_of_card_le

#check TopComb.HomotopyExtension.exists_extension_of_isConnBelow
/-- info: 'TopComb.HomotopyExtension.exists_extension_of_isConnBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.exists_extension_of_isConnBelow

#check TopComb.HomotopyExtension.exists_extension_realizationMap_of_isConnBelow
/-- info: 'TopComb.HomotopyExtension.exists_extension_realizationMap_of_isConnBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.exists_extension_realizationMap_of_isConnBelow

#check TopComb.HomotopyExtension.simplexRetract
/-- info: 'TopComb.HomotopyExtension.simplexRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.simplexRetract

#check TopComb.HomotopyExtension.continuous_simplexRetract
/-- info: 'TopComb.HomotopyExtension.continuous_simplexRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.continuous_simplexRetract

#check TopComb.HomotopyExtension.simplexRetract_nonneg
/-- info: 'TopComb.HomotopyExtension.simplexRetract_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.simplexRetract_nonneg

#check TopComb.HomotopyExtension.sum_simplexRetract
/-- info: 'TopComb.HomotopyExtension.sum_simplexRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.sum_simplexRetract

#check TopComb.HomotopyExtension.simplexRetract_eq_self
/-- info: 'TopComb.HomotopyExtension.simplexRetract_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.simplexRetract_eq_self

#check TopComb.HomotopyExtension.FullSimplex
/-- info: 'TopComb.HomotopyExtension.FullSimplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.FullSimplex

#check TopComb.HomotopyExtension.mem_space_top_of_simplex
/-- info: 'TopComb.HomotopyExtension.mem_space_top_of_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.mem_space_top_of_simplex

#check TopComb.HomotopyExtension.toSimplex
/-- info: 'TopComb.HomotopyExtension.toSimplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.toSimplex

#check TopComb.HomotopyExtension.toSimplex_coe
/-- info: 'TopComb.HomotopyExtension.toSimplex_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.toSimplex_coe

#check TopComb.HomotopyExtension.exists_tube_cutoff
/-- info: 'TopComb.HomotopyExtension.exists_tube_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.exists_tube_cutoff

#check TopComb.HomotopyExtension.exists_homotopy_extension_of_normalSpace
/-- info: 'TopComb.HomotopyExtension.exists_homotopy_extension_of_normalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.exists_homotopy_extension_of_normalSpace

#check TopComb.HomotopyExtension.exists_homotopy_extension
/-- info: 'TopComb.HomotopyExtension.exists_homotopy_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.exists_homotopy_extension

#check TopComb.HomotopyExtension.exists_extension_of_homotopic
/-- info: 'TopComb.HomotopyExtension.exists_extension_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.exists_extension_of_homotopic

#check TopComb.HomotopyExtension.exists_extension_of_homotopic_of_homeomorph
/-- info: 'TopComb.HomotopyExtension.exists_extension_of_homotopic_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.exists_extension_of_homotopic_of_homeomorph

