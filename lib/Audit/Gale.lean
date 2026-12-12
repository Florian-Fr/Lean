import TopComb.Convex.Gale

/-!
# Gale duality: statement and axiom audit

The linear-algebraic Gale correspondences of Section 2 of arXiv:2210.15423.
-/

#check TopComb.Gale.IsAffRel
#check TopComb.Gale.IsGaleDual

#check TopComb.Gale.gale_from_complement

/--
info: 'TopComb.Gale.gale_from_complement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gale.gale_from_complement

#check TopComb.Gale.complementary_row_spans

/--
info: 'TopComb.Gale.complementary_row_spans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gale.complementary_row_spans

#check TopComb.Gale.IsGaleDual.affRel_iff_exists_inner

/--
info: 'TopComb.Gale.IsGaleDual.affRel_iff_exists_inner' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gale.IsGaleDual.affRel_iff_exists_inner

#check TopComb.Gale.linearIndependent_coordinateRows_of_span

/--
info: 'TopComb.Gale.linearIndependent_coordinateRows_of_span' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gale.linearIndependent_coordinateRows_of_span

#check TopComb.Gale.exists_isGaleDual

/--
info: 'TopComb.Gale.exists_isGaleDual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gale.exists_isGaleDual
