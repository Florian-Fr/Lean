module

import TopComb.Homotopy.Triad

/-! # Axiom audit of the library: connected maps and the triad lemma

Prints the principal statements of `TopComb/Homotopy/Triad.lean` (`0`- and `1`-connected maps,
lifting classes of paths, and the triad lemma for `1`-connected maps into a finite union of closed
convex sets, used for Theorem I of arXiv:1602.04131) and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Triad.lean`. The file imports only the module of the
results it checks, not the root `TopComb`. -/

#check TopComb.IsZeroConnected
#check TopComb.IsOneConnected

#check TopComb.IsOneConnected.exists_lift
/-- info: 'TopComb.IsOneConnected.exists_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOneConnected.exists_lift

#check TopComb.isOneConnected_iff_lift
/-- info: 'TopComb.isOneConnected_iff_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOneConnected_iff_lift

#check TopComb.IsZeroConnected.comp
/-- info: 'TopComb.IsZeroConnected.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsZeroConnected.comp

#check TopComb.IsOneConnected.comp
/-- info: 'TopComb.IsOneConnected.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOneConnected.comp

#check TopComb.isOneConnected_homeomorph
/-- info: 'TopComb.isOneConnected_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOneConnected_homeomorph

#check TopComb.isOneConnected_of_contractibleSpace
/-- info: 'TopComb.isOneConnected_of_contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOneConnected_of_contractibleSpace

#check TopComb.isOneConnected_of_triad_convexCover
/-- info: 'TopComb.isOneConnected_of_triad_convexCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOneConnected_of_triad_convexCover
