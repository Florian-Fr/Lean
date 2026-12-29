import TopComb.TopologicalPach.CompactManifoldPach

/-! # Axiom audit for the compact-manifold Pach criterion

The actual relative diagonal and fundamental classes are constructed for compact
connected topological manifolds, including nonorientable ones. The sole map-specific
hypothesis in the compact criterion is vanishing pullback of its nonzero mod-two top
class. The sphere-product and torus endpoints have no such remaining hypothesis.
No all-nonsphere classification or upper-bound theorem is asserted here.
-/

#check TopComb.TopologicalPach.genericFaceIntersection_chain

/-- info:
  'TopComb.TopologicalPach.genericFaceIntersection_chain'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.genericFaceIntersection_chain

#check TopComb.TopologicalPach.genericFaceIntersection_support

/-- info:
  'TopComb.TopologicalPach.genericFaceIntersection_support'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.genericFaceIntersection_support

#check TopComb.TopologicalPach.genericFaceIntersection_vertex_coboundary

/-- info:
  'TopComb.TopologicalPach.genericFaceIntersection_vertex_coboundary'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.genericFaceIntersection_vertex_coboundary

#check TopComb.TopologicalPach.diagonal_dense_coboundary_of_small_lower

/-- info:
  'TopComb.TopologicalPach.diagonal_dense_coboundary_of_small_lower'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.diagonal_dense_coboundary_of_small_lower

#check TopComb.TopologicalPach.sharp_pach_of_supported_diagonal

/-- info:
  'TopComb.TopologicalPach.sharp_pach_of_supported_diagonal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.sharp_pach_of_supported_diagonal

#check TopComb.TopologicalPach.sharp_pach_of_supported_diagonal_one_class

/-- info:
  'TopComb.TopologicalPach.sharp_pach_of_supported_diagonal_one_class'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.sharp_pach_of_supported_diagonal_one_class

#check TopComb.TopologicalPach.modTwo_local_transport_eq

/-- info:
  'TopComb.TopologicalPach.modTwo_local_transport_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.modTwo_local_transport_eq

#check TopComb.TopologicalPach.modTwo_local_cone_bijective

/-- info:
  'TopComb.TopologicalPach.modTwo_local_cone_bijective'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.modTwo_local_cone_bijective

#check TopComb.TopologicalPach.modTwoTopHomologyIso

/-- info:
  'TopComb.TopologicalPach.modTwoTopHomologyIso'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.modTwoTopHomologyIso

#check TopComb.TopologicalPach.exists_nonzero_modTwo_top

/-- info:
  'TopComb.TopologicalPach.exists_nonzero_modTwo_top'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.exists_nonzero_modTwo_top

#check TopComb.TopologicalPach.modTwo_top_local_ne_zero

/-- info:
  'TopComb.TopologicalPach.modTwo_top_local_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.modTwo_top_local_ne_zero

#check TopComb.TopologicalPach.modTwoTopClass_eval_one

/-- info:
  'TopComb.TopologicalPach.modTwoTopClass_eval_one'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.modTwoTopClass_eval_one

#check TopComb.TopologicalPach.modTwo_local_class_eval_one

/-- info:
  'TopComb.TopologicalPach.modTwo_local_class_eval_one'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.modTwo_local_class_eval_one

#check TopComb.TopologicalPach.modTwo_point_class_eval_one

/-- info:
  'TopComb.TopologicalPach.modTwo_point_class_eval_one'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.modTwo_point_class_eval_one

#check TopComb.TopologicalPach.modTwoTopClass_ne_zero

/-- info:
  'TopComb.TopologicalPach.modTwoTopClass_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.modTwoTopClass_ne_zero

#check TopComb.TopologicalPach.modTwoTopClass_unique

/-- info:
  'TopComb.TopologicalPach.modTwoTopClass_unique'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.modTwoTopClass_unique

#check TopComb.TopologicalPach.modTwo_point_class_eq_top

/-- info:
  'TopComb.TopologicalPach.modTwo_point_class_eq_top'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.modTwo_point_class_eq_top

#check TopComb.TopologicalPach.diagonal_intersection_degree

/-- info:
  'TopComb.TopologicalPach.diagonal_intersection_degree'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.diagonal_intersection_degree

#check TopComb.TopologicalPach.exists_local_point_push_family

/-- info:
  'TopComb.TopologicalPach.exists_local_point_push_family'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.exists_local_point_push_family

#check TopComb.TopologicalPach.diagonal_isLocalProduct

/-- info:
  'TopComb.TopologicalPach.diagonal_isLocalProduct'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.diagonal_isLocalProduct

#check TopComb.TopologicalPach.exists_pointed_pair_generator

/-- info:
  'TopComb.TopologicalPach.exists_pointed_pair_generator'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.exists_pointed_pair_generator

#check TopComb.TopologicalPach.exists_manifold_diagonal_class

/-- info:
  'TopComb.TopologicalPach.exists_manifold_diagonal_class'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.exists_manifold_diagonal_class

#check TopComb.TopologicalPach.pointedSlice_class_ne_zero

/-- info:
  'TopComb.TopologicalPach.pointedSlice_class_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.pointedSlice_class_ne_zero

#check TopComb.TopologicalPach.diagonal_manifold_slice_degree

/-- info:
  'TopComb.TopologicalPach.diagonal_manifold_slice_degree'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.diagonal_manifold_slice_degree

#check TopComb.TopologicalPach.exists_normalized_manifold_diagonal

/-- info:
  'TopComb.TopologicalPach.exists_normalized_manifold_diagonal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.exists_normalized_manifold_diagonal

#check TopComb.TopologicalPach.compactManifold_sharp_pach_of_top_pullback_zero

/-- info:
  'TopComb.TopologicalPach.compactManifold_sharp_pach_of_top_pullback_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.compactManifold_sharp_pach_of_top_pullback_zero

#check TopComb.TopologicalPach.positiveSphereProduct_sharp_pach_equal

/-- info:
  'TopComb.TopologicalPach.positiveSphereProduct_sharp_pach_equal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.positiveSphereProduct_sharp_pach_equal

#check TopComb.TopologicalPach.torus_sharp_pach_equal

/-- info:
  'TopComb.TopologicalPach.torus_sharp_pach_equal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.torus_sharp_pach_equal

