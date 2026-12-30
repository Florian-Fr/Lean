import TopComb.Rips.Plateau.SimplexHeightUpper

/-!
Audit of the upper bound `swh(F_m) ≤ κ_bin(m + 2) - 1` (Proposition 5.2 of arXiv:2612.10355) and of
the general results used for it.
-/

#check @TopComb.Rips.Plateau.binaryOnes
/-- info: 'TopComb.Rips.Plateau.binaryOnes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.binaryOnes

#check @TopComb.Rips.Plateau.kappaBin
/-- info: 'TopComb.Rips.Plateau.kappaBin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.kappaBin

#check @TopComb.Rips.Plateau.kappaBin_spec
/-- info: 'TopComb.Rips.Plateau.kappaBin_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.kappaBin_spec

#check @TopComb.Rips.Plateau.kappaBin_eq_self_iff
/-- info: 'TopComb.Rips.Plateau.kappaBin_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.kappaBin_eq_self_iff

#check @TopComb.Rips.Plateau.kappaBin_three
/-- info: 'TopComb.Rips.Plateau.kappaBin_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.kappaBin_three

#check @TopComb.Rips.Plateau.kappaBin_four
/-- info: 'TopComb.Rips.Plateau.kappaBin_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.kappaBin_four

#check @TopComb.Rips.Plateau.kappaBin_five
/-- info: 'TopComb.Rips.Plateau.kappaBin_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.kappaBin_five

#check @TopComb.Rips.Plateau.kappaBin_six
/-- info: 'TopComb.Rips.Plateau.kappaBin_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.kappaBin_six

#check @TopComb.Rips.Plateau.kappaBin_nine
/-- info: 'TopComb.Rips.Plateau.kappaBin_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.kappaBin_nine

#check @TopComb.Rips.Plateau.binaryOnes_le_card_orbits
/-- info: 'TopComb.Rips.Plateau.binaryOnes_le_card_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.binaryOnes_le_card_orbits

#check @TopComb.Rips.Plateau.LabelledSimplex.heightLE_of_odd_index
/-- info: 'TopComb.Rips.Plateau.LabelledSimplex.heightLE_of_odd_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.LabelledSimplex.heightLE_of_odd_index

#check @TopComb.Rips.Plateau.LabelledSimplex.heightLE_cover_of_odd_choose
/-- info: 'TopComb.Rips.Plateau.LabelledSimplex.heightLE_cover_of_odd_choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.LabelledSimplex.heightLE_cover_of_odd_choose

#check @TopComb.Rips.Plateau.heightLE_simplexSpace_of_odd_choose
/-- info: 'TopComb.Rips.Plateau.heightLE_simplexSpace_of_odd_choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.heightLE_simplexSpace_of_odd_choose

#check @TopComb.Rips.Plateau.heightLE_simplexSpace_four
/-- info: 'TopComb.Rips.Plateau.heightLE_simplexSpace_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.heightLE_simplexSpace_four

#check @TopComb.Rips.Plateau.odd_index_halvesGroup
/-- info: 'TopComb.Rips.Plateau.odd_index_halvesGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.odd_index_halvesGroup

#check @TopComb.Rips.Plateau.sign_eq_of_mem_halvesGroup
/-- info: 'TopComb.Rips.Plateau.sign_eq_of_mem_halvesGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.sign_eq_of_mem_halvesGroup

#check @TopComb.Rips.Plateau.LabelledSimplex.heightLE_cover_halvesGroup
/-- info: 'TopComb.Rips.Plateau.LabelledSimplex.heightLE_cover_halvesGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.LabelledSimplex.heightLE_cover_halvesGroup

#check @TopComb.Rips.Plateau.heightLE_simplexSpace_of_two_pow
/-- info: 'TopComb.Rips.Plateau.heightLE_simplexSpace_of_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.heightLE_simplexSpace_of_two_pow

#check @TopComb.Rips.Plateau.heightLE_simplexSpace_kappaBin
/-- info: 'TopComb.Rips.Plateau.heightLE_simplexSpace_kappaBin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.heightLE_simplexSpace_kappaBin

#check @TopComb.Height.DoubleCover.AssociatedCover.isQuotientCoveringMap_toBase
/-- info: 'TopComb.Height.DoubleCover.AssociatedCover.isQuotientCoveringMap_toBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.AssociatedCover.isQuotientCoveringMap_toBase

#check @TopComb.Height.DoubleCover.AssociatedCover.exists_transfer_eq_w₁
/-- info: 'TopComb.Height.DoubleCover.AssociatedCover.exists_transfer_eq_w₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.AssociatedCover.exists_transfer_eq_w₁

#check @TopComb.Height.DoubleCover.AssociatedCover.power_w₁_eq_zero_of_monomial
/-- info: 'TopComb.Height.DoubleCover.AssociatedCover.power_w₁_eq_zero_of_monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.AssociatedCover.power_w₁_eq_zero_of_monomial

#check @TopComb.RepresentationBundle.sw_eq_choose_smul
/-- info: 'TopComb.RepresentationBundle.sw_eq_choose_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepresentationBundle.sw_eq_choose_smul

#check @TopComb.RepresentationBundle.mono_w₁_eq_zero_of_fixed
/-- info: 'TopComb.RepresentationBundle.mono_w₁_eq_zero_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepresentationBundle.mono_w₁_eq_zero_of_fixed
