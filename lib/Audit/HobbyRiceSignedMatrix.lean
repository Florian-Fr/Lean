module

import TopComb.HobbyRice.SignedMeasure
import TopComb.HobbyRice.MatrixVersion

/-! # Axiom audit: the Hobby–Rice theorem for signed measures and for matrices -/

#check TopComb.HobbyRice.exists_strict_cuts
/--
info: 'TopComb.HobbyRice.exists_strict_cuts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HobbyRice.exists_strict_cuts

#check TopComb.HobbyRice.setIntegral_signedMeasure_eq
/--
info: 'TopComb.HobbyRice.setIntegral_signedMeasure_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HobbyRice.setIntegral_signedMeasure_eq

#check TopComb.hobby_rice_signedMeasure
/--
info: 'TopComb.hobby_rice_signedMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hobby_rice_signedMeasure

#check TopComb.HobbyRice.AlternatesBetween
/--
info: 'TopComb.HobbyRice.AlternatesBetween' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HobbyRice.AlternatesBetween

#check TopComb.HobbyRice.alternatesBetween_iff
/--
info: 'TopComb.HobbyRice.alternatesBetween_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HobbyRice.alternatesBetween_iff

#check TopComb.HobbyRice.exists_strictMono_of_counter
/--
info: 'TopComb.HobbyRice.exists_strictMono_of_counter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HobbyRice.exists_strictMono_of_counter

#check TopComb.exists_alternatesBetween_mulVec_eq_zero
/--
info: 'TopComb.exists_alternatesBetween_mulVec_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_alternatesBetween_mulVec_eq_zero
