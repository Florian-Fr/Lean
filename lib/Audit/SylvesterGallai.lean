module

import TopComb.Geometry.SylvesterGallai.Points
import TopComb.Geometry.SylvesterGallai.Flats

/-! # Axiom audit: fractional Sylvester–Gallai theorems -/

#check TopComb.finrank_vectorSpan_add_one_le
/--
info: 'TopComb.finrank_vectorSpan_add_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_vectorSpan_add_one_le

#check TopComb.finrank_vectorSpan_lt_of_le_card_partners
/--
info: 'TopComb.finrank_vectorSpan_lt_of_le_card_partners' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_vectorSpan_lt_of_le_card_partners

#check TopComb.finrank_vectorSpan_union_add_one_le
/--
info: 'TopComb.finrank_vectorSpan_union_add_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_vectorSpan_union_add_one_le

#check TopComb.finrank_vectorSpan_add_one_le_of_coloring
/--
info: 'TopComb.finrank_vectorSpan_add_one_le_of_coloring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_vectorSpan_add_one_le_of_coloring

#check TopComb.finrank_vectorSpan_le_of_three_colors
/--
info: 'TopComb.finrank_vectorSpan_le_of_three_colors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_vectorSpan_le_of_three_colors

#check TopComb.exists_subset_finrank_vectorSpan_le_of_collinear_triples
/--
info: 'TopComb.exists_subset_finrank_vectorSpan_le_of_collinear_triples' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_subset_finrank_vectorSpan_le_of_collinear_triples

#check TopComb.finrank_vectorSpan_add_one_le_of_flats
/--
info: 'TopComb.finrank_vectorSpan_add_one_le_of_flats' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_vectorSpan_add_one_le_of_flats

#check TopComb.finrank_vectorSpan_add_one_le_of_elementary_flats
/--
info: 'TopComb.finrank_vectorSpan_add_one_le_of_elementary_flats' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_vectorSpan_add_one_le_of_elementary_flats
