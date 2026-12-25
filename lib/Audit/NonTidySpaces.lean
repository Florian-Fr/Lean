import TopComb.Index.TwistedProducts
import TopComb.Index.NonTidySpaces

/-! # Axiom audit of the library: free Z/2-spaces of coindex one and arbitrary height

Checks that the results listed here depend on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/NonTidySpaces.lean`. -/

-- Theorem 1.2: the height of a twisted product with a sphere
#check TopComb.Z2.ht_twistProd_sphere

/--
info: 'TopComb.Z2.ht_twistProd_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ht_twistProd_sphere

-- The two inequalities
#check TopComb.Z2.HeightGE.twistProd_sphere

/--
info: 'TopComb.Z2.HeightGE.twistProd_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.HeightGE.twistProd_sphere

#check TopComb.Z2.HeightLE.twistProd_sphere

/--
info: 'TopComb.Z2.HeightLE.twistProd_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.HeightLE.twistProd_sphere

-- The bound from an odd function
#check TopComb.Z2.HeightLE.succ_of_odd

/--
info: 'TopComb.Z2.HeightLE.succ_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.HeightLE.succ_of_odd

-- Theorem 1.1: height n and coindex 1
#check TopComb.Z2.exists_ht_eq_coind_eq_one

/--
info: 'TopComb.Z2.exists_ht_eq_coind_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.exists_ht_eq_coind_eq_one

#check TopComb.Z2.ht_circleTower

/--
info: 'TopComb.Z2.ht_circleTower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ht_circleTower

#check TopComb.Z2.coind_circleTower

/--
info: 'TopComb.Z2.coind_circleTower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coind_circleTower

-- Theorem 2.3: coindex two and the fundamental group of the orbit space
#check TopComb.Z2.coindexGE_two_iff

/--
info: 'TopComb.Z2.coindexGE_two_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coindexGE_two_iff
