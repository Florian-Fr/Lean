module

import CompactTransformationGroups.ChapterV.Plumbing

/-! The statements of Theorem V.8.1 and of Example V.5.2 (the linear action and the homology
spheres) in `CompactTransformationGroups/ChapterV/Plumbing.lean`: each `#print axioms` is guarded to
list only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.plumbing_chain
/-- info: 'CompactTransformationGroups.plumbing_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.plumbing_chain

#check CompactTransformationGroups.plumbing_boundary
/-- info: 'CompactTransformationGroups.plumbing_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.plumbing_boundary

#check CompactTransformationGroups.plumbing_boundary_one
/-- info: 'CompactTransformationGroups.plumbing_boundary_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.plumbing_boundary_one

#check CompactTransformationGroups.theorem_V_8_1
/-- info: 'CompactTransformationGroups.theorem_V_8_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_V_8_1

#check CompactTransformationGroups.theorem_V_8_1_disk
/-- info: 'CompactTransformationGroups.theorem_V_8_1_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_V_8_1_disk

#check CompactTransformationGroups.example_V_5_2_linear
/-- info: 'CompactTransformationGroups.example_V_5_2_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.example_V_5_2_linear

#check CompactTransformationGroups.example_V_5_2_reflection
/-- info: 'CompactTransformationGroups.example_V_5_2_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.example_V_5_2_reflection

#check CompactTransformationGroups.example_V_5_2_fixed_torus
/-- info: 'CompactTransformationGroups.example_V_5_2_fixed_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.example_V_5_2_fixed_torus

#check CompactTransformationGroups.example_V_5_2_homology_spheres
/-- info: 'CompactTransformationGroups.example_V_5_2_homology_spheres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.example_V_5_2_homology_spheres
