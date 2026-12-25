import TopComb.Index.BrouwerMappings

/-! # Axiom audit of the library: the theorems of Brouwer's paper on mappings of manifolds

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/BrouwerMappings.lean`. -/

#check TopComb.BrouwerMappings.existsUnique_degree
/-- info: 'TopComb.BrouwerMappings.existsUnique_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrouwerMappings.existsUnique_degree

#check TopComb.BrouwerMappings.degree_eq_of_homotopic
/-- info: 'TopComb.BrouwerMappings.degree_eq_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrouwerMappings.degree_eq_of_homotopic

#check TopComb.BrouwerMappings.degree_eq_sum_localIndex
/-- info: 'TopComb.BrouwerMappings.degree_eq_sum_localIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrouwerMappings.degree_eq_sum_localIndex

#check TopComb.BrouwerMappings.degree_eq_zero_of_not_denseRange
/-- info: 'TopComb.BrouwerMappings.degree_eq_zero_of_not_denseRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrouwerMappings.degree_eq_zero_of_not_denseRange

#check TopComb.BrouwerMappings.mapFundamentalClass_eq_zero_of_noncompactSpace
/-- info: 'TopComb.BrouwerMappings.mapFundamentalClass_eq_zero_of_noncompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrouwerMappings.mapFundamentalClass_eq_zero_of_noncompactSpace

#check TopComb.BrouwerMappings.mapFundamentalClass_eq_zero_of_isEmpty
/-- info: 'TopComb.BrouwerMappings.mapFundamentalClass_eq_zero_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrouwerMappings.mapFundamentalClass_eq_zero_of_isEmpty

#check TopComb.BrouwerMappings.nonempty_homologicalOrientation_of_ne_zero
/-- info: 'TopComb.BrouwerMappings.nonempty_homologicalOrientation_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrouwerMappings.nonempty_homologicalOrientation_of_ne_zero

#check TopComb.BrouwerMappings.degree_eq_sphereDegree
/-- info: 'TopComb.BrouwerMappings.degree_eq_sphereDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrouwerMappings.degree_eq_sphereDegree

#check TopComb.BrouwerMappings.exists_eq_zero_of_tangent
/-- info: 'TopComb.BrouwerMappings.exists_eq_zero_of_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrouwerMappings.exists_eq_zero_of_tangent

#check TopComb.BrouwerMappings.sphereDegree_of_forall_ne
/-- info: 'TopComb.BrouwerMappings.sphereDegree_of_forall_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrouwerMappings.sphereDegree_of_forall_ne

#check TopComb.BrouwerMappings.exists_fixedPoint_of_not_dense
/-- info: 'TopComb.BrouwerMappings.exists_fixedPoint_of_not_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrouwerMappings.exists_fixedPoint_of_not_dense

#check TopComb.BrouwerMappings.exists_fixedPoint_of_homotopic_id
/-- info: 'TopComb.BrouwerMappings.exists_fixedPoint_of_homotopic_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrouwerMappings.exists_fixedPoint_of_homotopic_id

#check TopComb.BrouwerMappings.exists_fixedPoint_of_homotopic_reflection
/-- info: 'TopComb.BrouwerMappings.exists_fixedPoint_of_homotopic_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrouwerMappings.exists_fixedPoint_of_homotopic_reflection

#check TopComb.BrouwerMappings.exists_sphereDegree_eq
/-- info: 'TopComb.BrouwerMappings.exists_sphereDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrouwerMappings.exists_sphereDegree_eq

#check TopComb.BrouwerMappings.exists_fixedPoint_closedBall
/-- info: 'TopComb.BrouwerMappings.exists_fixedPoint_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrouwerMappings.exists_fixedPoint_closedBall

#check TopComb.BrouwerMappings.exists_fixedPoint_of_homeomorph_closedBall
/-- info: 'TopComb.BrouwerMappings.exists_fixedPoint_of_homeomorph_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrouwerMappings.exists_fixedPoint_of_homeomorph_closedBall
