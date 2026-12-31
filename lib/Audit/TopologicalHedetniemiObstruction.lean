import TopComb.Hedetniemi.Clifford
import TopComb.Hedetniemi.KU.CharacterDegree

/-! Trivial multiples of the sign line bundle (Lemma 9) and families of nullhomotopies (Lemmas 11
and 14 of *Counterexamples to the topological Hedetniemi conjecture*): public statements and their
transitive axioms. The theorem of Landweber occurs only as the explicit hypothesis
`LandweberDivisibility 4 (landweberExponent 4)` of `nullFamilyObstruction_three_four`; this
hypothesis is proved in `TopComb.Hedetniemi.KU.QuaternionicIndex`. -/

#check TopComb.Hedetniemi.TrivialSignBundle.of_le
/--
info: 'TopComb.Hedetniemi.TrivialSignBundle.of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.TrivialSignBundle.of_le

#check TopComb.Hedetniemi.trivialSignBundle_iff
/--
info: 'TopComb.Hedetniemi.trivialSignBundle_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.trivialSignBundle_iff

#check TopComb.Hedetniemi.trivialSignBundle_two_pow
/--
info: 'TopComb.Hedetniemi.trivialSignBundle_two_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.trivialSignBundle_two_pow

#check TopComb.Hedetniemi.trivialSignBundle_four_four
/--
info: 'TopComb.Hedetniemi.trivialSignBundle_four_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.trivialSignBundle_four_four

#check TopComb.Hedetniemi.NullFamilyObstruction.mono
/--
info: 'TopComb.Hedetniemi.NullFamilyObstruction.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.NullFamilyObstruction.mono

#check TopComb.Hedetniemi.nullFamilyObstruction_of_large
/--
info: 'TopComb.Hedetniemi.nullFamilyObstruction_of_large' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.nullFamilyObstruction_of_large

#check TopComb.Hedetniemi.nullFamilyObstruction_two_mul_add_two
/--
info: 'TopComb.Hedetniemi.nullFamilyObstruction_two_mul_add_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.nullFamilyObstruction_two_mul_add_two

#check TopComb.Hedetniemi.no_nullFamily_of_parity
/--
info: 'TopComb.Hedetniemi.no_nullFamily_of_parity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.no_nullFamily_of_parity

#check TopComb.Hedetniemi.nullFamilyObstruction_two_mul
/--
info: 'TopComb.Hedetniemi.nullFamilyObstruction_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.nullFamilyObstruction_two_mul

#check TopComb.Hedetniemi.NullFamily.two_pow_dvd_fixedCircleDegree
/--
info: 'TopComb.Hedetniemi.NullFamily.two_pow_dvd_fixedCircleDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.NullFamily.two_pow_dvd_fixedCircleDegree

#check TopComb.Hedetniemi.landweberDivisibility_iff
/--
info: 'TopComb.Hedetniemi.landweberDivisibility_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.landweberDivisibility_iff

#check TopComb.Hedetniemi.landweberDivisibility_two_mul
/--
info: 'TopComb.Hedetniemi.landweberDivisibility_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.landweberDivisibility_two_mul

#check TopComb.Hedetniemi.landweberDivisibility_of_mod_eight
/--
info: 'TopComb.Hedetniemi.landweberDivisibility_of_mod_eight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.landweberDivisibility_of_mod_eight

#check TopComb.Hedetniemi.LandweberDivisibility.nullFamilyObstruction
/--
info: 'TopComb.Hedetniemi.LandweberDivisibility.nullFamilyObstruction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.LandweberDivisibility.nullFamilyObstruction

#check TopComb.Hedetniemi.nullFamilyObstruction_three_four
/--
info: 'TopComb.Hedetniemi.nullFamilyObstruction_three_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hedetniemi.nullFamilyObstruction_three_four

#check TopComb.UnitaryRep.two_pow_dvd_fixedDegree
/--
info: 'TopComb.UnitaryRep.two_pow_dvd_fixedDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.two_pow_dvd_fixedDegree
