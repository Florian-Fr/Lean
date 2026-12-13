import TopComb.Homotopy.RationalHurewicz

/-!
# Axiom audit for the rational Hurewicz theorem in a range

The declarations below give the rational Hurewicz theorem in a range (Serre), used for
Theorem 9 (2) and Theorem 1 (3) of arXiv:2210.11316, and its ingredients.
-/

#check TopComb.isAddTorsion_singularHomology_int_of_subsingleton_rat
#check TopComb.isAddTorsion_homotopyGroup_of_subsingleton_rat
#check TopComb.IsEilenbergMacLaneSpace.subsingleton_singularHomology_of_forall_isUnit_addOrderOf
#check TopComb.isIso_singularHomologyMap_of_isEilenbergMacLaneSpace_fiber_of_isAddTorsion
#check TopComb.isIso_singularHomologyMap_nConnectedCoverProj_rat
#check TopComb.isAddTorsion_homotopyGroup_of_subsingleton_rat_homology
#check TopComb.isAddTorsion_homotopyGroup_of_subsingleton_rat_homology_pathComponent

/--
info: 'TopComb.isAddTorsion_singularHomology_int_of_subsingleton_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAddTorsion_singularHomology_int_of_subsingleton_rat

/--
info: 'TopComb.isAddTorsion_homotopyGroup_of_subsingleton_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAddTorsion_homotopyGroup_of_subsingleton_rat

/--
info: 'TopComb.IsEilenbergMacLaneSpace.subsingleton_singularHomology_of_forall_isUnit_addOrderOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEilenbergMacLaneSpace.subsingleton_singularHomology_of_forall_isUnit_addOrderOf

/--
info: 'TopComb.isIso_singularHomologyMap_of_isEilenbergMacLaneSpace_fiber_of_isAddTorsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_singularHomologyMap_of_isEilenbergMacLaneSpace_fiber_of_isAddTorsion

/--
info: 'TopComb.isIso_singularHomologyMap_nConnectedCoverProj_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_singularHomologyMap_nConnectedCoverProj_rat

/--
info: 'TopComb.isAddTorsion_homotopyGroup_of_subsingleton_rat_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAddTorsion_homotopyGroup_of_subsingleton_rat_homology

/--
info: 'TopComb.isAddTorsion_homotopyGroup_of_subsingleton_rat_homology_pathComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAddTorsion_homotopyGroup_of_subsingleton_rat_homology_pathComponent
