import TopComb.Tverberg.HellCycles

/-!
# Hell's connectivity lemma for cycles: statement and axiom audit

Hell's lemma for graphs of maximum degree two and `q ≥ 5` (arXiv:0704.2713) and Theorem 3.3 of
arXiv:1710.09434 for paths and cycles and prime powers `r ≥ 5` depend only on the axioms listed
in the guards.
-/

#check TopComb.IndCx.boxConn_of_cycleInv

/--
info: 'TopComb.IndCx.boxConn_of_cycleInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.boxConn_of_cycleInv

#check TopComb.IndCx.isConnBelow_indCx_boxGraph_of_maxDeg_two

/--
info: 'TopComb.IndCx.isConnBelow_indCx_boxGraph_of_maxDeg_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.isConnBelow_indCx_boxGraph_of_maxDeg_two

#check TopComb.tverbergCx_avoidMaxDegTwo_of_five_le

/--
info: 'TopComb.tverbergCx_avoidMaxDegTwo_of_five_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tverbergCx_avoidMaxDegTwo_of_five_le

#check TopComb.tverbergCx_avoidDegreeTwo

/--
info: 'TopComb.tverbergCx_avoidDegreeTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tverbergCx_avoidDegreeTwo
