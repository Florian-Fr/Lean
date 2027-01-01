import TopComb.KneserRamsey.BlueEdge
import TopComb.KneserRamsey.Copies
import TopComb.KneserRamsey.Density
import TopComb.KneserRamsey.Triangle
import TopComb.KneserRamsey.TriangleLower

/-! # Ramsey numbers in Kneser graphs (arXiv:2510.25734) -/

#check TopComb.KneserRamsey.exists_completeForces
/-- info: 'TopComb.KneserRamsey.exists_completeForces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.exists_completeForces

#check TopComb.KneserRamsey.exists_forces
/-- info: 'TopComb.KneserRamsey.exists_forces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.exists_forces

#check TopComb.KneserRamsey.kneserRamsey_one
/-- info: 'TopComb.KneserRamsey.kneserRamsey_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.kneserRamsey_one

#check TopComb.KneserRamsey.kneserRamsey_comm
/-- info: 'TopComb.KneserRamsey.kneserRamsey_comm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.kneserRamsey_comm

#check TopComb.KneserRamsey.kneserRamsey_le_mul
/-- info: 'TopComb.KneserRamsey.kneserRamsey_le_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.kneserRamsey_le_mul

#check TopComb.KneserRamsey.mul_max_le_kneserRamsey
/-- info: 'TopComb.KneserRamsey.mul_max_le_kneserRamsey' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.mul_max_le_kneserRamsey

#check TopComb.KneserRamsey.exists_monochromatic_triangle_empty_inter
/-- info: 'TopComb.KneserRamsey.exists_monochromatic_triangle_empty_inter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.exists_monochromatic_triangle_empty_inter

#check TopComb.KneserRamsey.exists_triangle_of_density
/-- info: 'TopComb.KneserRamsey.exists_triangle_of_density' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.exists_triangle_of_density

#check TopComb.KneserRamsey.kneserRamsey_le_neighbors
/-- info: 'TopComb.KneserRamsey.kneserRamsey_le_neighbors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.kneserRamsey_le_neighbors

#check TopComb.KneserRamsey.kneserRamsey_diag_le
/-- info: 'TopComb.KneserRamsey.kneserRamsey_diag_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.kneserRamsey_diag_le

#check TopComb.KneserRamsey.kneserRamsey_pred_le
/-- info: 'TopComb.KneserRamsey.kneserRamsey_pred_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.kneserRamsey_pred_le

#check TopComb.KneserRamsey.kneserRamsey_three_le
/-- info: 'TopComb.KneserRamsey.kneserRamsey_three_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.kneserRamsey_three_le

#check TopComb.KneserRamsey.ramsey_add_le_kneserRamsey
/-- info: 'TopComb.KneserRamsey.ramsey_add_le_kneserRamsey' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.ramsey_add_le_kneserRamsey

#check TopComb.KneserRamsey.triangle_lower
/-- info: 'TopComb.KneserRamsey.triangle_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.triangle_lower

#check TopComb.KneserRamsey.exists_hyperForces
/-- info: 'TopComb.KneserRamsey.exists_hyperForces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.exists_hyperForces

#check TopComb.KneserRamsey.hyperRamsey_le_of_palvolgyiForces
/-- info: 'TopComb.KneserRamsey.hyperRamsey_le_of_palvolgyiForces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.hyperRamsey_le_of_palvolgyiForces

#check TopComb.KneserRamsey.exists_coloring_of_hyperRamsey_pred
/-- info: 'TopComb.KneserRamsey.exists_coloring_of_hyperRamsey_pred' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.exists_coloring_of_hyperRamsey_pred

#check TopComb.exists_disjoint_of_color
/-- info: 'TopComb.exists_disjoint_of_color' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_disjoint_of_color

#check TopComb.KneserRamsey.exists_forces_of_density
/-- info: 'TopComb.KneserRamsey.exists_forces_of_density' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.exists_forces_of_density

#check TopComb.KneserRamsey.image_kneserGraph_two_mul
/-- info: 'TopComb.KneserRamsey.image_kneserGraph_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.image_kneserGraph_two_mul

#check TopComb.KneserRamsey.SetPairs.card_le_choose
/-- info: 'TopComb.KneserRamsey.SetPairs.card_le_choose' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.SetPairs.card_le_choose

#check TopComb.KneserRamsey.SetPairs.equality
/-- info: 'TopComb.KneserRamsey.SetPairs.equality' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.SetPairs.equality

#check TopComb.KneserRamsey.exists_no_inducedMono
/-- info: 'TopComb.KneserRamsey.exists_no_inducedMono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.exists_no_inducedMono

#check TopComb.KneserRamsey.exists_no_monochromatic_copy
/-- info: 'TopComb.KneserRamsey.exists_no_monochromatic_copy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.exists_no_monochromatic_copy

#check TopComb.KneserRamsey.multiKneserRamsey_le_neighbors
/-- info: 'TopComb.KneserRamsey.multiKneserRamsey_le_neighbors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserRamsey.multiKneserRamsey_le_neighbors
