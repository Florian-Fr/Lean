import TopComb.TopologicalPach.SphereProductPach
import TopComb.TopologicalPach.Covering

/-! # Axiom audit for the sharp Pach lower bound on S² × S²

The all-PL-nonsphere manuscript theorem and the matching Bukh–Hubard upper
bound are not assertions of this audit. The final declarations below have
no geometric certificate assumptions.
-/

#check TopComb.TopologicalPach.exists_dense_facetPattern

/-- info:
  'TopComb.TopologicalPach.exists_dense_facetPattern'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.exists_dense_facetPattern

#check TopComb.TopologicalPach.exists_dense_clique_of_coboundary

/-- info:
  'TopComb.TopologicalPach.exists_dense_clique_of_coboundary'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.exists_dense_clique_of_coboundary

#check TopComb.TopologicalPach.exists_PachFamily_of_hasBox_hitIn

/-- info:
  'TopComb.TopologicalPach.exists_PachFamily_of_hasBox_hitIn'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.exists_PachFamily_of_hasBox_hitIn

#check TopComb.TopologicalPach.exists_sharp_box_of_facetCoboundary

/-- info:
  'TopComb.TopologicalPach.exists_sharp_box_of_facetCoboundary'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.exists_sharp_box_of_facetCoboundary

#check TopComb.TopologicalPach.sharp_Pach_of_dense_coboundary

/-- info:
  'TopComb.TopologicalPach.sharp_Pach_of_dense_coboundary'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.sharp_Pach_of_dense_coboundary

#check TopComb.TopologicalPach.pull_cup_eq_zero

/-- info:
  'TopComb.TopologicalPach.pull_cup_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.pull_cup_eq_zero

#check TopComb.TopologicalPach.pull_sphereProduct_top_eq_zero

/-- info:
  'TopComb.TopologicalPach.pull_sphereProduct_top_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.pull_sphereProduct_top_eq_zero

#check TopComb.TopologicalPach.range_cellSimplexMap

/-- info:
  'TopComb.TopologicalPach.range_cellSimplexMap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.range_cellSimplexMap

#check TopComb.TopologicalPach.orderedFaceChain_boundary

/-- info:
  'TopComb.TopologicalPach.orderedFaceChain_boundary'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.orderedFaceChain_boundary

#check TopComb.TopologicalPach.isConnBelow_complex

/-- info:
  'TopComb.TopologicalPach.isConnBelow_complex'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.isConnBelow_complex

#check TopComb.TopologicalPach.sphereProduct_originalFace_coboundary

/-- info:
  'TopComb.TopologicalPach.sphereProduct_originalFace_coboundary'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.sphereProduct_originalFace_coboundary

#check TopComb.TopologicalPach.sphereProduct_vertex_intersection_coboundary_fixed

/-- info:
  'TopComb.TopologicalPach.sphereProduct_vertex_intersection_coboundary_fixed'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.sphereProduct_vertex_intersection_coboundary_fixed

#check TopComb.TopologicalPach.subsingleton_H_top_noncompact

/-- info:
  'TopComb.TopologicalPach.subsingleton_H_top_noncompact'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.subsingleton_H_top_noncompact

#check TopComb.TopologicalPach.pull_eq_zero_of_infinite_fundamentalGroup

/-- info:
  'TopComb.TopologicalPach.pull_eq_zero_of_infinite_fundamentalGroup'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.pull_eq_zero_of_infinite_fundamentalGroup

#check TopComb.TopologicalPach.exists_sphere2DiagonalClass

/-- info:
  'TopComb.TopologicalPach.exists_sphere2DiagonalClass'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.exists_sphere2DiagonalClass

#check TopComb.TopologicalPach.sphereProductTopClass_ne_zero

/-- info:
  'TopComb.TopologicalPach.sphereProductTopClass_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.sphereProductTopClass_ne_zero

#check TopComb.TopologicalPach.sphereProductDiagonalClass_sliceLeft

/-- info:
  'TopComb.TopologicalPach.sphereProductDiagonalClass_sliceLeft'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.sphereProductDiagonalClass_sliceLeft

#check TopComb.TopologicalPach.sphereProductDiagonalClass_sliceRight

/-- info:
  'TopComb.TopologicalPach.sphereProductDiagonalClass_sliceRight'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.sphereProductDiagonalClass_sliceRight

#check TopComb.TopologicalPach.exists_small_singular_cycle

/-- info:
  'TopComb.TopologicalPach.exists_small_singular_cycle'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.exists_small_singular_cycle

#check TopComb.TopologicalPach.exists_small_sSet_cycle

/-- info:
  'TopComb.TopologicalPach.exists_small_sSet_cycle'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.exists_small_sSet_cycle

#check TopComb.TopologicalPach.intersectionEval_simplex_support

/-- info:
  'TopComb.TopologicalPach.intersectionEval_simplex_support'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.intersectionEval_simplex_support

#check TopComb.TopologicalPach.orderedFaceIntersection_norm_le

/-- info:
  'TopComb.TopologicalPach.orderedFaceIntersection_norm_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.orderedFaceIntersection_norm_le

#check TopComb.TopologicalPach.sphereProduct_intersection_degree

/-- info:
  'TopComb.TopologicalPach.sphereProduct_intersection_degree'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.sphereProduct_intersection_degree

#check TopComb.TopologicalPach.multipartite_uniform_cofilling

/-- info:
  'TopComb.TopologicalPach.multipartite_uniform_cofilling'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.multipartite_uniform_cofilling

#check TopComb.TopologicalPach.exists_large_singular_vertex_intersection

/-- info:
  'TopComb.TopologicalPach.exists_large_singular_vertex_intersection'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.exists_large_singular_vertex_intersection

#check TopComb.TopologicalPach.exists_uniform_lower_face_bound

/-- info:
  'TopComb.TopologicalPach.exists_uniform_lower_face_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.exists_uniform_lower_face_bound

#check TopComb.TopologicalPach.sphereProduct_dense_coboundary_of_small_lower

/-- info:
  'TopComb.TopologicalPach.sphereProduct_dense_coboundary_of_small_lower'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.sphereProduct_dense_coboundary_of_small_lower

#check TopComb.TopologicalPach.sharp_pach_of_low_face_coboundary

/-- info:
  'TopComb.TopologicalPach.sharp_pach_of_low_face_coboundary'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.sharp_pach_of_low_face_coboundary

#check TopComb.TopologicalPach.sphereProduct_sharp_pach_equal

/-- info:
  'TopComb.TopologicalPach.sphereProduct_sharp_pach_equal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.sphereProduct_sharp_pach_equal

#check TopComb.TopologicalPach.sphereProduct_sharp_pach

/-- info:
  'TopComb.TopologicalPach.sphereProduct_sharp_pach'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.sphereProduct_sharp_pach
