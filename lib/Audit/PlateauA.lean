import TopComb.Hom.BoxComplexHomologyConn
import TopComb.Homology.HomologyConn
import TopComb.Homotopy.FiniteGeneration.SubmonoidTorsion
import TopComb.Homotopy.SphereDegreePower
import TopComb.Index.HomologicalCoindex
import TopComb.Index.HomologyConnCoindex
import TopComb.Index.OddPowerMap
import TopComb.Rips.Plateau.FiniteSubsets

/-!
# Axiom audit: a homological lower bound for the coindex (arXiv:2612.10355, Section 4 and 6)
-/

#check @TopComb.finite_homotopyGroup_of_forall_submonoid_torsion
#check @TopComb.finite_odd_homotopyGroup_of_modTwo_homology
#check @TopComb.homotopyGroup_map_comp_eq_zpow
#check @TopComb.nullhomotopic_comp_of_forall_zpow_eq_one
#check @TopComb.exists_odd_sphereMap_sphereDegree_eq
#check @TopComb.Z2.coindexGE_succ_of_odd_card
#check @TopComb.Z2.coindexGE_of_modTwo_homology
#check @TopComb.Z2.coindexGE_of_finiteCWType
#check @TopComb.le_homologyConn_iff
#check @TopComb.homologyConn_eq_neg_two_iff
#check @TopComb.homologyConn_congr
#check @TopComb.Z2.natCast_le_intCoind_iff
#check @TopComb.Z2.intCoind_eq_neg_one_iff
#check @TopComb.Z2.homologyConn_add_one_le_intCoind_iff
#check @TopComb.Z2.homologyConn_add_one_le_intCoind
#check @TopComb.suspensionUnitsHomeomorph_symm_neg_one_smul
#check @TopComb.Z2.homologyConn_suspension_add_one_le_intCoind
#check @TopComb.Z2.homologyConn_join_bot_add_one_le_intCoind
#check @TopComb.Lovasz.homologyConn_boxComplexZero_add_one_le_intCoind
#check @TopComb.Rips.Plateau.coindexGE_action_of_modTwo_homology
#check @TopComb.Rips.Plateau.cnk_le_of_modTwo_homology
#check @TopComb.Rips.Plateau.coindexGE_sphereThickening_of_finset
#check @TopComb.Rips.Plateau.cnk_le_of_finset
#check @TopComb.Rips.Plateau.threshold_le_of_finset

/-- info: 'TopComb.finite_homotopyGroup_of_forall_submonoid_torsion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_homotopyGroup_of_forall_submonoid_torsion

/-- info: 'TopComb.finite_odd_homotopyGroup_of_modTwo_homology' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_odd_homotopyGroup_of_modTwo_homology

/-- info: 'TopComb.homotopyGroup_map_comp_eq_zpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyGroup_map_comp_eq_zpow

/-- info: 'TopComb.nullhomotopic_comp_of_forall_zpow_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_comp_of_forall_zpow_eq_one

/-- info: 'TopComb.exists_odd_sphereMap_sphereDegree_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_odd_sphereMap_sphereDegree_eq

/-- info: 'TopComb.Z2.coindexGE_succ_of_odd_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coindexGE_succ_of_odd_card

/-- info: 'TopComb.Z2.coindexGE_of_modTwo_homology' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coindexGE_of_modTwo_homology

/-- info: 'TopComb.Z2.coindexGE_of_finiteCWType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coindexGE_of_finiteCWType

/-- info: 'TopComb.le_homologyConn_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_homologyConn_iff

/-- info: 'TopComb.homologyConn_eq_neg_two_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyConn_eq_neg_two_iff

/-- info: 'TopComb.homologyConn_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyConn_congr

/-- info: 'TopComb.Z2.natCast_le_intCoind_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.natCast_le_intCoind_iff

/-- info: 'TopComb.Z2.intCoind_eq_neg_one_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.intCoind_eq_neg_one_iff

/-- info: 'TopComb.Z2.homologyConn_add_one_le_intCoind_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.homologyConn_add_one_le_intCoind_iff

/-- info: 'TopComb.Z2.homologyConn_add_one_le_intCoind' depends on
axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.homologyConn_add_one_le_intCoind

/-- info: 'TopComb.suspensionUnitsHomeomorph_symm_neg_one_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspensionUnitsHomeomorph_symm_neg_one_smul

/-- info: 'TopComb.Z2.homologyConn_suspension_add_one_le_intCoind' depends on
axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.homologyConn_suspension_add_one_le_intCoind

/-- info: 'TopComb.Z2.homologyConn_join_bot_add_one_le_intCoind' depends on
axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.homologyConn_join_bot_add_one_le_intCoind

/-- info: 'TopComb.Lovasz.homologyConn_boxComplexZero_add_one_le_intCoind' depends on
axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.homologyConn_boxComplexZero_add_one_le_intCoind

/-- info: 'TopComb.Rips.Plateau.coindexGE_action_of_modTwo_homology' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.coindexGE_action_of_modTwo_homology

/-- info: 'TopComb.Rips.Plateau.cnk_le_of_modTwo_homology' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.cnk_le_of_modTwo_homology

/-- info: 'TopComb.Rips.Plateau.coindexGE_sphereThickening_of_finset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.coindexGE_sphereThickening_of_finset

/-- info: 'TopComb.Rips.Plateau.cnk_le_of_finset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.cnk_le_of_finset

/-- info: 'TopComb.Rips.Plateau.threshold_le_of_finset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.threshold_le_of_finset
