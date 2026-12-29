import TopComb.VoronoiDiagrams.DistanceSectorIteration

/-! # Axiom audit: distance k-sectors

The main results of K. Imai, A. Kawamura, J. Matoušek, D. Reem and T. Tokuyama, *Distance k-sectors
exist*, arXiv:0912.4164. -/

#check TopComb.DistanceSectors.exists_isDistanceSector

/--
info: 'TopComb.DistanceSectors.exists_isDistanceSector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DistanceSectors.exists_isDistanceSector

#check TopComb.DistanceSectors.exists_isDistanceSector_euclideanSpace

/--
info: 'TopComb.DistanceSectors.exists_isDistanceSector_euclideanSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DistanceSectors.exists_isDistanceSector_euclideanSpace

#check TopComb.DistanceSectors.exists_isGradation

/--
info: 'TopComb.DistanceSectors.exists_isGradation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DistanceSectors.exists_isGradation

#check TopComb.DistanceSectors.isDistanceSector_iff_exists_isGradation

/--
info: 'TopComb.DistanceSectors.isDistanceSector_iff_exists_isGradation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DistanceSectors.isDistanceSector_iff_exists_isGradation

#check TopComb.DistanceSectors.isGradation_iterate

/--
info: 'TopComb.DistanceSectors.isGradation_iterate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DistanceSectors.isGradation_iterate

#check TopComb.DistanceSectors.isStart_least

/--
info: 'TopComb.DistanceSectors.isStart_least' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DistanceSectors.isStart_least

#check TopComb.DistanceSectors.dominanceRegion_eq_closure_compl

/--
info: 'TopComb.DistanceSectors.dominanceRegion_eq_closure_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DistanceSectors.dominanceRegion_eq_closure_compl

#check TopComb.DistanceSectors.dominanceRegion_bisector_eq

/--
info: 'TopComb.DistanceSectors.dominanceRegion_bisector_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DistanceSectors.dominanceRegion_bisector_eq

#check TopComb.DistanceSectors.not_exists_isDistanceSector_three

/--
info: 'TopComb.DistanceSectors.not_exists_isDistanceSector_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DistanceSectors.not_exists_isDistanceSector_three

#check TopComb.DistanceSectors.mem_dominanceRegion_iff

/--
info: 'TopComb.DistanceSectors.mem_dominanceRegion_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DistanceSectors.mem_dominanceRegion_iff

#check TopComb.DistanceSectors.mem_bisector_iff

/--
info: 'TopComb.DistanceSectors.mem_bisector_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DistanceSectors.mem_bisector_iff
