module

import TopComb.Polytope.ColorfulKomiya

/-! # Axiom audit of the library: the colorful polytopal KKMS theorem

Prints the principal statements of `TopComb/Polytope/Surjective.lean` (face-preserving self-maps
of polytopes are surjective), `TopComb/Polytope/FineTriangulation.lean` (fine triangulations of
polytopes with the faces as subcomplexes), `TopComb/Polytope/DerivedColoring.lean` (colored
derived subdivisions) and `TopComb/Polytope/ColorfulKomiya.lean` (the polytopal Sperner–Shapley
theorem and the colorful polytopal KKMS theorem, for closed and for open sets) and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/PolytopeKomiya.lean`. The file
imports only the module of the results it checks, not the root `TopComb`. -/

#check TopComb.Polytope.nearestPt_mem
/-- info: 'TopComb.Polytope.nearestPt_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.nearestPt_mem

#check TopComb.Polytope.inner_sub_nearestPt_le_zero
/-- info: 'TopComb.Polytope.inner_sub_nearestPt_le_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.inner_sub_nearestPt_le_zero

#check TopComb.Polytope.dist_nearestPt_le
/-- info: 'TopComb.Polytope.dist_nearestPt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.dist_nearestPt_le

#check TopComb.Polytope.lipschitzWith_nearestPt
/-- info: 'TopComb.Polytope.lipschitzWith_nearestPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.lipschitzWith_nearestPt

#check TopComb.Polytope.continuous_nearestPt
/-- info: 'TopComb.Polytope.continuous_nearestPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.continuous_nearestPt

#check TopComb.Polytope.minimalFace_subset_minimalFace
/-- info: 'TopComb.Polytope.minimalFace_subset_minimalFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.minimalFace_subset_minimalFace

#check TopComb.Polytope.subset_of_isFace_of_mem_intrinsicInterior
/-- info: 'TopComb.Polytope.subset_of_isFace_of_mem_intrinsicInterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.subset_of_isFace_of_mem_intrinsicInterior

#check TopComb.Polytope.subset_minimalFace_of_mem_intrinsicInterior
/-- info: 'TopComb.Polytope.subset_minimalFace_of_mem_intrinsicInterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.subset_minimalFace_of_mem_intrinsicInterior

#check TopComb.Polytope.surjOn_of_mem_minimalFace
/-- info: 'TopComb.Polytope.surjOn_of_mem_minimalFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.surjOn_of_mem_minimalFace

#check TopComb.Polytope.isConvexCell_of_isPolytope
/-- info: 'TopComb.Polytope.isConvexCell_of_isPolytope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isConvexCell_of_isPolytope

#check TopComb.Polytope.exists_fine_triangulation_of_isPolytope
/-- info: 'TopComb.Polytope.exists_fine_triangulation_of_isPolytope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.exists_fine_triangulation_of_isPolytope

#check TopComb.Polytope.exists_derived_coloring
/-- info: 'TopComb.Polytope.exists_derived_coloring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.exists_derived_coloring

#check TopComb.Polytope.NonemptyFace.finite
/-- info: 'TopComb.Polytope.NonemptyFace.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.NonemptyFace.finite

#check TopComb.Polytope.exists_mem_convexHull_image
/-- info: 'TopComb.Polytope.exists_mem_convexHull_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.exists_mem_convexHull_image

#check TopComb.Polytope.exists_approx
/-- info: 'TopComb.Polytope.exists_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.exists_approx

#check TopComb.Polytope.colorful_komiya
/-- info: 'TopComb.Polytope.colorful_komiya' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.colorful_komiya

#check TopComb.Polytope.colorful_komiya_isOpen
/-- info: 'TopComb.Polytope.colorful_komiya_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.colorful_komiya_isOpen
