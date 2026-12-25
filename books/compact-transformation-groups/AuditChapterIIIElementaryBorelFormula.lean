module

import CompactTransformationGroups.ChapterIII.ElementaryBorelFormula

/-! The statements of
`CompactTransformationGroups/ChapterIII/ElementaryBorelFormula.lean` (Borel's formula for `(ℤ_p)ᵏ`,
the remark after Theorem III.10.12): the `#print axioms` of each is guarded to list only Lean's
three standard axioms. -/

#check CompactTransformationGroups.remark_III_10_12_elementary
/-- info: 'CompactTransformationGroups.remark_III_10_12_elementary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_III_10_12_elementary

#check CompactTransformationGroups.remark_III_10_12_elementary_of_pow_eq_one
/-- info: 'CompactTransformationGroups.remark_III_10_12_elementary_of_pow_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_III_10_12_elementary_of_pow_eq_one

#check CompactTransformationGroups.remark_III_10_12_elementary_disk
/-- info: 'CompactTransformationGroups.remark_III_10_12_elementary_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactTransformationGroups.remark_III_10_12_elementary_disk
