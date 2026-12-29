module

import TopComb.Kneser.GaleCover

/-! # Axiom audit: Kneser's conjecture from Gale's lemma and open covers -/

#check TopComb.exists_disjoint_eq_of_gale
/--
info: 'TopComb.exists_disjoint_eq_of_gale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_disjoint_eq_of_gale

#check TopComb.le_chromaticNumber_kneserGraph_of_gale
/--
info: 'TopComb.le_chromaticNumber_kneserGraph_of_gale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_chromaticNumber_kneserGraph_of_gale
