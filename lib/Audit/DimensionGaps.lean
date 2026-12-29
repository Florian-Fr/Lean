import TopComb.DimensionGaps.FreeFaces
import TopComb.DimensionGaps.Skeleton

/-! # Axiom audit of the dimension gaps of Matoušek and Tancer, arXiv:0803.3520 -/

open TopComb.Leray.DimensionGaps

#check TopComb.Leray.DimensionGaps.exists_injOn_of_faceNerve

/-- info:
  'TopComb.Leray.DimensionGaps.exists_injOn_of_faceNerve'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.DimensionGaps.exists_injOn_of_faceNerve

#check TopComb.Leray.DimensionGaps.isCollapsible_nerveFaces_of_card_le

/-- info:
  'TopComb.Leray.DimensionGaps.isCollapsible_nerveFaces_of_card_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.DimensionGaps.isCollapsible_nerveFaces_of_card_le

#check TopComb.Leray.DimensionGaps.hasRepresentation_faceNerve

/-- info:
  'TopComb.Leray.DimensionGaps.hasRepresentation_faceNerve'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.DimensionGaps.hasRepresentation_faceNerve

#check TopComb.Leray.DimensionGaps.collapsibilityNumber_faceNerve

/-- info:
  'TopComb.Leray.DimensionGaps.collapsibilityNumber_faceNerve'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.DimensionGaps.collapsibilityNumber_faceNerve

#check TopComb.Leray.DimensionGaps.not_hasRepresentation_faceNerve

/-- info:
  'TopComb.Leray.DimensionGaps.not_hasRepresentation_faceNerve'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.DimensionGaps.not_hasRepresentation_faceNerve

#check TopComb.Leray.DimensionGaps.exists_collapsibilityNumber_representation

/-- info:
  'TopComb.Leray.DimensionGaps.exists_collapsibilityNumber_representation'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.DimensionGaps.exists_collapsibilityNumber_representation

#check TopComb.Leray.DimensionGaps.lerayNumber_plane

/-- info:
  'TopComb.Leray.DimensionGaps.lerayNumber_plane'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.DimensionGaps.lerayNumber_plane

#check TopComb.Leray.DimensionGaps.plane_bound

/-- info:
  'TopComb.Leray.DimensionGaps.plane_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.DimensionGaps.plane_bound

#check TopComb.Leray.DimensionGaps.FreeFaceBound.add

/-- info:
  'TopComb.Leray.DimensionGaps.FreeFaceBound.add'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.DimensionGaps.FreeFaceBound.add

#check TopComb.Leray.DimensionGaps.exists_lerayNumber_two_mul_collapsibilityNumber_three_mul

/-- info:
  'TopComb.Leray.DimensionGaps.exists_lerayNumber_two_mul_collapsibilityNumber_three_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.DimensionGaps.exists_lerayNumber_two_mul_collapsibilityNumber_three_mul
