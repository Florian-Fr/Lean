module

import TopComb.Subdivisions.Main

/-! The main results on triangulations of point configurations and their transitive axioms. -/

#check TopComb.Subdivisions.Subdivision
/--
info: 'TopComb.Subdivisions.Subdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.Subdivision

#check TopComb.Subdivisions.Subdivision.isMin_iff
/--
info: 'TopComb.Subdivisions.Subdivision.isMin_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.Subdivision.isMin_iff

#check TopComb.Subdivisions.regularSubdivision
/--
info: 'TopComb.Subdivisions.regularSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.regularSubdivision

#check TopComb.Subdivisions.dense_isTriangulation
/--
info: 'TopComb.Subdivisions.dense_isTriangulation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.dense_isTriangulation

#check TopComb.Subdivisions.exists_isTriangulation_le_regularSubdivision
/--
info: 'TopComb.Subdivisions.exists_isTriangulation_le_regularSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.exists_isTriangulation_le_regularSubdivision

#check TopComb.Subdivisions.Subdivision.exists_isTriangulation_le
/--
info: 'TopComb.Subdivisions.Subdivision.exists_isTriangulation_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.Subdivision.exists_isTriangulation_le

#check TopComb.Subdivisions.mem_delaunaySubdivision_iff
/--
info: 'TopComb.Subdivisions.mem_delaunaySubdivision_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.mem_delaunaySubdivision_iff

#check TopComb.Subdivisions.secondaryFaceOrderIso
/--
info: 'TopComb.Subdivisions.secondaryFaceOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.secondaryFaceOrderIso

#check TopComb.Subdivisions.extremePoints_secondaryPolytope
/--
info: 'TopComb.Subdivisions.extremePoints_secondaryPolytope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.extremePoints_secondaryPolytope

#check TopComb.Subdivisions.affineDim_secondaryPolytope
/--
info: 'TopComb.Subdivisions.affineDim_secondaryPolytope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.affineDim_secondaryPolytope

#check TopComb.Subdivisions.secondaryPolygonOrderIso
/--
info: 'TopComb.Subdivisions.secondaryPolygonOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.secondaryPolygonOrderIso

#check TopComb.Subdivisions.secondaryLineOrderIso
/--
info: 'TopComb.Subdivisions.secondaryLineOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.secondaryLineOrderIso

#check TopComb.Subdivisions.isTriangulation_iff_of_circuit
/--
info: 'TopComb.Subdivisions.isTriangulation_iff_of_circuit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.isTriangulation_iff_of_circuit

#check TopComb.Subdivisions.Subdivision.IsFlip
/--
info: 'TopComb.Subdivisions.Subdivision.IsFlip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.Subdivision.IsFlip

#check TopComb.Subdivisions.isFlip_of_adj
/--
info: 'TopComb.Subdivisions.isFlip_of_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.isFlip_of_adj

#check TopComb.Subdivisions.reflTransGen_isFlip
/--
info: 'TopComb.Subdivisions.reflTransGen_isFlip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.reflTransGen_isFlip

#check TopComb.Subdivisions.card_isFlip_ge
/--
info: 'TopComb.Subdivisions.card_isFlip_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.card_isFlip_ge

#check TopComb.Subdivisions.reflTransGen_isFlip_planar
/--
info: 'TopComb.Subdivisions.reflTransGen_isFlip_planar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.reflTransGen_isFlip_planar

#check TopComb.Subdivisions.bracketOrderIso
/--
info: 'TopComb.Subdivisions.bracketOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.bracketOrderIso

#check TopComb.Subdivisions.triangulationEquiv_apply
/--
info: 'TopComb.Subdivisions.triangulationEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.triangulationEquiv_apply

#check TopComb.Subdivisions.le_iff_reflTransGen_lt
/--
info: 'TopComb.Subdivisions.le_iff_reflTransGen_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.le_iff_reflTransGen_lt

#check TopComb.Subdivisions.contractible_or_sphere_tamari
/--
info: 'TopComb.Subdivisions.contractible_or_sphere_tamari' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.contractible_or_sphere_tamari

#check TopComb.Subdivisions.mu_tamari
/--
info: 'TopComb.Subdivisions.mu_tamari' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.mu_tamari

#check TopComb.Subdivisions.mu_bot_top_tamari
/--
info: 'TopComb.Subdivisions.mu_bot_top_tamari' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.mu_bot_top_tamari

#check TopComb.Subdivisions.Subdivision.IsAlmostTriangulation.isTriangulation_le_iff
/--
info: 'TopComb.Subdivisions.Subdivision.IsAlmostTriangulation.isTriangulation_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.Subdivision.IsAlmostTriangulation.isTriangulation_le_iff

#check TopComb.Subdivisions.gkzVector_injOn
/--
info: 'TopComb.Subdivisions.gkzVector_injOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.gkzVector_injOn

#check TopComb.Subdivisions.lowerHullIntegral_eq_iff
/--
info: 'TopComb.Subdivisions.lowerHullIntegral_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.lowerHullIntegral_eq_iff

#check TopComb.Subdivisions.exists_isFlip_insert
/--
info: 'TopComb.Subdivisions.exists_isFlip_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.exists_isFlip_insert

#check TopComb.Subdivisions.exists_reflTransGen_isFlip_full
/--
info: 'TopComb.Subdivisions.exists_reflTransGen_isFlip_full' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.exists_reflTransGen_isFlip_full

#check TopComb.Subdivisions.Subdivision.le_regularSubdivision_of_isLocallyRegular
/--
info: 'TopComb.Subdivisions.Subdivision.le_regularSubdivision_of_isLocallyRegular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.Subdivision.le_regularSubdivision_of_isLocallyRegular

#check TopComb.Subdivisions.exists_isAlmostTriangulation
/--
info: 'TopComb.Subdivisions.exists_isAlmostTriangulation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.exists_isAlmostTriangulation

#check TopComb.Subdivisions.isUpFlip_iff_lt
/--
info: 'TopComb.Subdivisions.isUpFlip_iff_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.isUpFlip_iff_lt

#check TopComb.Subdivisions.nonempty_homotopyEquiv_sphere_tamari
/--
info: 'TopComb.Subdivisions.nonempty_homotopyEquiv_sphere_tamari' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.nonempty_homotopyEquiv_sphere_tamari

#check TopComb.Subdivisions.IsConvexPolygon.isRegular
/--
info: 'TopComb.Subdivisions.IsConvexPolygon.isRegular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subdivisions.IsConvexPolygon.isRegular
