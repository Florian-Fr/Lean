module

import TopComb.Geometry.QuotientManifold.SliceCharts
import TopComb.Geometry.QuotientManifold.SubmanifoldRelation

/-! Axiom audit of quotients of manifolds by equivalence relations, tom Dieck I.(5.1). -/

#check @TopComb.QuotientSlice
/--
info: 'TopComb.QuotientSlice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientSlice

#check @TopComb.HasSmoothTransports
/--
info: 'TopComb.HasSmoothTransports' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasSmoothTransports

#check @TopComb.HasSmoothTransports.isOpenQuotientMap
/--
info: 'TopComb.HasSmoothTransports.isOpenQuotientMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasSmoothTransports.isOpenQuotientMap

#check @TopComb.QuotientSlice.quotientCoord
/--
info: 'TopComb.QuotientSlice.quotientCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientSlice.quotientCoord

#check @TopComb.QuotientSlice.quotientCoord_mk
/--
info: 'TopComb.QuotientSlice.quotientCoord_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientSlice.quotientCoord_mk

#check @TopComb.QuotientSlice.mk_point_coord
/--
info: 'TopComb.QuotientSlice.mk_point_coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientSlice.mk_point_coord

#check @TopComb.QuotientSlice.chart
/--
info: 'TopComb.QuotientSlice.chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientSlice.chart

#check @TopComb.QuotientSlice.contDiffAt_quotientCoord_point
/--
info: 'TopComb.QuotientSlice.contDiffAt_quotientCoord_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientSlice.contDiffAt_quotientCoord_point

#check @TopComb.quotientChartedSpaceOfSlices
/--
info: 'TopComb.quotientChartedSpaceOfSlices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientChartedSpaceOfSlices

#check @TopComb.isManifold_quotientChartedSpaceOfSlices
/--
info: 'TopComb.isManifold_quotientChartedSpaceOfSlices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifold_quotientChartedSpaceOfSlices

#check @TopComb.isSubmersion_quotientMk_of_slices
/--
info: 'TopComb.isSubmersion_quotientMk_of_slices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSubmersion_quotientMk_of_slices

#check @TopComb.exists_splitting_of_surjective
/--
info: 'TopComb.exists_splitting_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_splitting_of_surjective

#check @TopComb.hasSmoothTransports_of_isSubmersion
/--
info: 'TopComb.hasSmoothTransports_of_isSubmersion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasSmoothTransports_of_isSubmersion

#check @TopComb.exists_quotientSlice
/--
info: 'TopComb.exists_quotientSlice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_quotientSlice

#check @TopComb.exists_isManifold_quotient
/--
info: 'TopComb.exists_isManifold_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isManifold_quotient

#check @TopComb.t2Space_quotient_of_isSubmersion
/--
info: 'TopComb.t2Space_quotient_of_isSubmersion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_quotient_of_isSubmersion
