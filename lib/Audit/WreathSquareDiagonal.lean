module

import TopComb.WreathSquare.Retract

/-! # Axiom audit of the library: the diagonal of `(X × X × S^k)/±`

Prints the statements on the map `δ : X × ℝP^k → (X × X × S^k)/±`, `(x, [s]) ↦ [x, x, s]`: its
naturality, the injectivity of `δ^*` in high degrees for a compact Euclidean neighbourhood
retract `X`, the vanishing of compatible families of classes that restrict to zero on the
diagonal, and the theorem that `(X × X × S^k)/±` is a Euclidean neighbourhood retract. Checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on
no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/WreathSquareDiagonal.lean`. -/

#check TopComb.WreathSquare.projectiveMap_projection
/-- info: 'TopComb.WreathSquare.projectiveMap_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.projectiveMap_projection

#check TopComb.WreathSquare.isOpenQuotientMap_projection
/-- info: 'TopComb.WreathSquare.isOpenQuotientMap_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.isOpenQuotientMap_projection

#check TopComb.WreathSquare.isOpenQuotientMap_prod_projection
/-- info: 'TopComb.WreathSquare.isOpenQuotientMap_prod_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.isOpenQuotientMap_prod_projection

#check TopComb.WreathSquare.diagonal_projection
/-- info: 'TopComb.WreathSquare.diagonal_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.diagonal_projection

#check TopComb.WreathSquare.prod_projective_hom_ext
/-- info: 'TopComb.WreathSquare.prod_projective_hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.prod_projective_hom_ext

#check TopComb.WreathSquare.toProjective_comp_diagonal
/-- info: 'TopComb.WreathSquare.toProjective_comp_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.toProjective_comp_diagonal

#check TopComb.WreathSquare.diagonal_comp_prodMk
/-- info: 'TopComb.WreathSquare.diagonal_comp_prodMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.diagonal_comp_prodMk

#check TopComb.WreathSquare.isClosedEmbedding_diagonal
/-- info: 'TopComb.WreathSquare.isClosedEmbedding_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.isClosedEmbedding_diagonal

#check TopComb.WreathSquare.mapOdd_comp_diagonal
/-- info: 'TopComb.WreathSquare.mapOdd_comp_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.mapOdd_comp_diagonal

#check TopComb.WreathSquare.map_comp_diagonal
/-- info: 'TopComb.WreathSquare.map_comp_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.map_comp_diagonal

#check TopComb.WreathSquare.mapSphere_comp_diagonal
/-- info: 'TopComb.WreathSquare.mapSphere_comp_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.mapSphere_comp_diagonal

#check TopComb.WreathSquare.pull_diagonal_firstClass
/-- info: 'TopComb.WreathSquare.pull_diagonal_firstClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pull_diagonal_firstClass

#check TopComb.WreathSquare.inclusion_comp_diagonal
/-- info: 'TopComb.WreathSquare.inclusion_comp_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.inclusion_comp_diagonal

#check TopComb.WreathSquare.inclusion_comp_fibre
/-- info: 'TopComb.WreathSquare.inclusion_comp_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.inclusion_comp_fibre

#check TopComb.WreathSquare.map_comp_inclusion
/-- info: 'TopComb.WreathSquare.map_comp_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.map_comp_inclusion

#check TopComb.WreathSquare.pull_inclusion_firstClass
/-- info: 'TopComb.WreathSquare.pull_inclusion_firstClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pull_inclusion_firstClass

#check TopComb.Height.subsingleton_prod_of_forall
/-- info: 'TopComb.Height.subsingleton_prod_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.subsingleton_prod_of_forall

#check TopComb.Height.DoubleCover.pull_mono_w₁_eq_zero_of_odd
/-- info: 'TopComb.Height.DoubleCover.pull_mono_w₁_eq_zero_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.pull_mono_w₁_eq_zero_of_odd

#check TopComb.WreathSquare.Cover.subsingleton_cohomology_of_lt
/-- info: 'TopComb.WreathSquare.Cover.subsingleton_cohomology_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.Cover.subsingleton_cohomology_of_lt

#check TopComb.WreathSquare.cup_firstClass_injective
/-- info: 'TopComb.WreathSquare.cup_firstClass_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.cup_firstClass_injective

#check TopComb.WreathSquare.mono_cup_injective
/-- info: 'TopComb.WreathSquare.mono_cup_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.mono_cup_injective

#check TopComb.WreathSquare.pull_mono_firstClass_offDiagonal
/-- info: 'TopComb.WreathSquare.pull_mono_firstClass_offDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pull_mono_firstClass_offDiagonal

#check TopComb.WreathSquare.exists_near_diagonal
/-- info: 'TopComb.WreathSquare.exists_near_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.exists_near_diagonal

#check TopComb.WreathSquare.exists_pull_diagonal_injective
/-- info: 'TopComb.WreathSquare.exists_pull_diagonal_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.exists_pull_diagonal_injective

#check TopComb.WreathSquare.eq_zero_of_pull_diagonal_eq_zero
/-- info: 'TopComb.WreathSquare.eq_zero_of_pull_diagonal_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.eq_zero_of_pull_diagonal_eq_zero

#check TopComb.WreathSquare.isENR
/-- info: 'TopComb.WreathSquare.isENR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.isENR

#check TopComb.WreathSquare.isEuclideanNeighborhoodRetract
/-- info: 'TopComb.WreathSquare.isEuclideanNeighborhoodRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.isEuclideanNeighborhoodRetract

#check TopComb.WreathTower.isEuclideanNeighborhoodRetract
/-- info: 'TopComb.WreathTower.isEuclideanNeighborhoodRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.isEuclideanNeighborhoodRetract

#check TopComb.WreathTower.exists_pull_diagonal_injective
/-- info: 'TopComb.WreathTower.exists_pull_diagonal_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.exists_pull_diagonal_injective

#check TopComb.WreathTower.eq_zero_of_pull_diagonal_eq_zero
/-- info: 'TopComb.WreathTower.eq_zero_of_pull_diagonal_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.eq_zero_of_pull_diagonal_eq_zero
