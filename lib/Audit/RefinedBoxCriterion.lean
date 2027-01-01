import TopComb.BoxCriterion.ClosedStrata
import TopComb.BoxCriterion.Criterion
import TopComb.BoxCriterion.StrataInjectivity
import TopComb.Cech.RelativeFibres
import TopComb.TverbergGraphs.RefinedCriterion

/-! The refined `G`-box criterion, Theorem 2.3 of arXiv:2611.41670: public statements and their
transitive axioms. -/

#check TopComb.Cech.exists_isOpen_subsetRestrict_rel_eq_zero
/--
info: 'TopComb.Cech.exists_isOpen_subsetRestrict_rel_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isOpen_subsetRestrict_rel_eq_zero

#check TopComb.Cech.eq_zero_of_restrict_fibres
/--
info: 'TopComb.Cech.eq_zero_of_restrict_fibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_restrict_fibres

#check TopComb.Cech.subsingleton_cohomology_preimage_of_fibres
/--
info: 'TopComb.Cech.subsingleton_cohomology_preimage_of_fibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_preimage_of_fibres

#check TopComb.BoxCriterion.injective_borelPullback_of_paths
/--
info: 'TopComb.BoxCriterion.injective_borelPullback_of_paths' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxCriterion.injective_borelPullback_of_paths

#check TopComb.BoxCriterion.false_of_injective_borelPullback
/--
info: 'TopComb.BoxCriterion.false_of_injective_borelPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxCriterion.false_of_injective_borelPullback

#check TopComb.BoxCriterion.false_of_acyclic_fibres
/--
info: 'TopComb.BoxCriterion.false_of_acyclic_fibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxCriterion.false_of_acyclic_fibres

#check TopComb.BoxCriterion.exists_path_of_not_isClosed_nonpos
/--
info: 'TopComb.BoxCriterion.exists_path_of_not_isClosed_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxCriterion.exists_path_of_not_isClosed_nonpos

#check TopComb.BoxCriterion.false_of_closed_strata
/--
info: 'TopComb.BoxCriterion.false_of_closed_strata' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxCriterion.false_of_closed_strata

#check TopComb.TverbergGraphs.exists_isTverbergFace_of_closed_strata
/--
info: 'TopComb.TverbergGraphs.exists_isTverbergFace_of_closed_strata' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.exists_isTverbergFace_of_closed_strata

#check TopComb.TverbergGraphs.exists_disjoint_faces_of_closed_strata
/--
info: 'TopComb.TverbergGraphs.exists_disjoint_faces_of_closed_strata' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.exists_disjoint_faces_of_closed_strata
