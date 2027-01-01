import TopComb.LefschetzFixedPoint.ChainMaps
import TopComb.HomologicalConnectivity.Basic
import TopComb.HomologicalConnectivity.CechCohomology

/-! Homological connectivity of simplicial complexes and the comparison with Čech cohomology, for
arXiv:2609.12483, arXiv:2610.32086 and arXiv:2611.41670: public statements and their transitive
axioms. -/

#check TopComb.IsAcyclicBelow.sup
/--
info: 'TopComb.IsAcyclicBelow.sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAcyclicBelow.sup

#check TopComb.isAcyclicBelow_of_cone_homologicalConnectivity
/--
info: 'TopComb.isAcyclicBelow_of_cone_homologicalConnectivity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAcyclicBelow_of_cone_homologicalConnectivity

#check TopComb.IsAcyclicBelow.of_deletion_link
/--
info: 'TopComb.IsAcyclicBelow.of_deletion_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAcyclicBelow.of_deletion_link

#check TopComb.IsAcyclicBelow.of_links
/--
info: 'TopComb.IsAcyclicBelow.of_links' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAcyclicBelow.of_links

#check TopComb.IsAcyclicBelow.of_links_of_card_le
/--
info: 'TopComb.IsAcyclicBelow.of_links_of_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAcyclicBelow.of_links_of_card_le

#check TopComb.IsAcyclicBelow.biSup
/--
info: 'TopComb.IsAcyclicBelow.biSup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAcyclicBelow.biSup

#check TopComb.isIso_pointCohomologyMap_of_isENR
/--
info: 'TopComb.isIso_pointCohomologyMap_of_isENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_pointCohomologyMap_of_isENR

#check TopComb.isIso_pointCohomologyMap_poly
/--
info: 'TopComb.isIso_pointCohomologyMap_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_pointCohomologyMap_poly

#check TopComb.isIso_pointCohomologyMap_of_homeomorph
/--
info: 'TopComb.isIso_pointCohomologyMap_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_pointCohomologyMap_of_homeomorph

-- Preserve the original public cone-acyclicity declaration audit as well.
#check TopComb.isAcyclicBelow_of_cone
/--
info: 'TopComb.isAcyclicBelow_of_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAcyclicBelow_of_cone
