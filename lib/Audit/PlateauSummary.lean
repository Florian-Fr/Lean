import TopComb.Rips.Plateau.SimplexCoindex
import TopComb.Rips.Plateau.Summary

/-! Audit: the bounds and values of Section 5 of arXiv:2612.10355 in their printed form
(Proposition 5.2, Corollary 5.3, Theorem 5.6, Main Theorem D, Corollary 5.10). -/

#check @TopComb.Rips.Plateau.radonNumber_le
#check @TopComb.Rips.Plateau.radonNumber_sub_one_le_ht
#check @TopComb.Rips.Plateau.ht_simplexSpace_bounds
#check @TopComb.Rips.Plateau.cutoff_bounds
#check @TopComb.Rips.Plateau.cutoff_le_add_kappaBin
#check @TopComb.Rips.Plateau.coind_lt_ht_simplexJoin_four
#check @TopComb.Rips.Plateau.exact_cutoffs
#check @TopComb.Rips.Plateau.radonNumber_four
#check @TopComb.Rips.Plateau.low_dimensional_summary

/--
info: 'TopComb.Rips.Plateau.radonNumber_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.radonNumber_le

/--
info: 'TopComb.Rips.Plateau.radonNumber_sub_one_le_ht' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.radonNumber_sub_one_le_ht

/--
info: 'TopComb.Rips.Plateau.ht_simplexSpace_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.ht_simplexSpace_bounds

/--
info: 'TopComb.Rips.Plateau.cutoff_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.cutoff_bounds

/--
info: 'TopComb.Rips.Plateau.cutoff_le_add_kappaBin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.cutoff_le_add_kappaBin

/--
info: 'TopComb.Rips.Plateau.coind_lt_ht_simplexJoin_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.coind_lt_ht_simplexJoin_four

/--
info: 'TopComb.Rips.Plateau.exact_cutoffs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.exact_cutoffs

/--
info: 'TopComb.Rips.Plateau.radonNumber_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.radonNumber_four

/--
info: 'TopComb.Rips.Plateau.low_dimensional_summary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.low_dimensional_summary
