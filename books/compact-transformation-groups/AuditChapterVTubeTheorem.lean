module

import CompactTransformationGroups.ChapterV.TubeTheorem

/-! The statements of the Tube Theorem V.4.2 (with its second part) and of the `G`-spaces
`W(ρ, σ, ψ)` of Section V.5 in `CompactTransformationGroups/ChapterV/TubeTheorem.lean`: each
`#print axioms` is guarded to list only axioms among Lean's three standard ones. -/

#check CompactTransformationGroups.theorem_V_4_2
/-- info: 'CompactTransformationGroups.theorem_V_4_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_V_4_2

#check CompactTransformationGroups.theorem_V_4_2_second_part
/-- info: 'CompactTransformationGroups.theorem_V_4_2_second_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.theorem_V_4_2_second_part

#check CompactTransformationGroups.section_V_5_glueSpaceOver
/-- info: 'CompactTransformationGroups.section_V_5_glueSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.section_V_5_glueSpaceOver

#check CompactTransformationGroups.section_V_5_homotopy_invariance
/-- info: 'CompactTransformationGroups.section_V_5_homotopy_invariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.section_V_5_homotopy_invariance
