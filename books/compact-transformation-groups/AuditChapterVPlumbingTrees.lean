module

import CompactTransformationGroups.ChapterV.PlumbingTrees

/-! The statements of Section V.8 on the plumbing according to a tree in
`CompactTransformationGroups/ChapterV/PlumbingTrees.lean`: each `#print axioms` is guarded to list
only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.plumbing_tree
/-- info: 'CompactTransformationGroups.plumbing_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.plumbing_tree

#check CompactTransformationGroups.plumbing_tree_manifold
/-- info: 'CompactTransformationGroups.plumbing_tree_manifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.plumbing_tree_manifold

#check CompactTransformationGroups.plumbing_tree_boundary
/-- info: 'CompactTransformationGroups.plumbing_tree_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.plumbing_tree_boundary

#check CompactTransformationGroups.plumbing_tree_fixedPoints
/-- info: 'CompactTransformationGroups.plumbing_tree_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.plumbing_tree_fixedPoints

#check CompactTransformationGroups.plumbing_tree_simplyConnected
/-- info: 'CompactTransformationGroups.plumbing_tree_simplyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.plumbing_tree_simplyConnected

#check CompactTransformationGroups.plumbing_tree_cohomology
/-- info: 'CompactTransformationGroups.plumbing_tree_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.plumbing_tree_cohomology

#check CompactTransformationGroups.plumbing_tree_simplyConnectedSpace
/-- info: 'CompactTransformationGroups.plumbing_tree_simplyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.plumbing_tree_simplyConnectedSpace

#check CompactTransformationGroups.plumbing_tree_matrix
/-- info: 'CompactTransformationGroups.plumbing_tree_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.plumbing_tree_matrix

#check CompactTransformationGroups.plumbing_tree_boundary_cohomology
/-- info: 'CompactTransformationGroups.plumbing_tree_boundary_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.plumbing_tree_boundary_cohomology

#check CompactTransformationGroups.plumbing_tree_determinant
/-- info: 'CompactTransformationGroups.plumbing_tree_determinant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.plumbing_tree_determinant

#check CompactTransformationGroups.plumbing_eEight
/-- info: 'CompactTransformationGroups.plumbing_eEight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.plumbing_eEight

#check CompactTransformationGroups.plumbing_eEight_sphere
/-- info: 'CompactTransformationGroups.plumbing_eEight_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.plumbing_eEight_sphere
