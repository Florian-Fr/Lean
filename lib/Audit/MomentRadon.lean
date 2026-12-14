module

import TopComb.Convex.MomentRadon

/-! # Axiom audit of the library: Radon pairs on the moment curve

Prints the principal statements of `TopComb/Convex/MomentRadon.lean` and checks that each depends
on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/MomentRadon.lean`. -/

#check TopComb.MomentCurve.iff_even_of_alternating
/-- info: 'TopComb.MomentCurve.iff_even_of_alternating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentCurve.iff_even_of_alternating

#check TopComb.MomentCurve.exists_strictMono_alternating
/-- info: 'TopComb.MomentCurve.exists_strictMono_alternating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentCurve.exists_strictMono_alternating
