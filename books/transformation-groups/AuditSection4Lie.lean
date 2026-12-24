module

import TomDieck.ChapterII.Section4Lie

/-! # Axiom audit: Chapter II, Section 4 for compact Lie groups

Prints the statements of `TomDieck/ChapterII/Section4Lie.lean` and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true AuditSection4Lie.lean`.
-/

#check @TomDieck.weylComplexLie
/--
info: 'TomDieck.weylComplexLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.weylComplexLie

#check @TomDieck.base_weylComplex_lie
/--
info: 'TomDieck.base_weylComplex_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.base_weylComplex_lie

#check @TomDieck.free_weylComplex_lie
/--
info: 'TomDieck.free_weylComplex_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.free_weylComplex_lie

#check @TomDieck.display_II_4_1_lie
/--
info: 'TomDieck.display_II_4_1_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_4_1_lie

#check @TomDieck.finite_iff_discreteTopology_lie
/--
info: 'TomDieck.finite_iff_discreteTopology_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.finite_iff_discreteTopology_lie

#check @TomDieck.baseConstantLie
/--
info: 'TomDieck.baseConstantLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.baseConstantLie

#check @TomDieck.exists_belowHomotopy_weylComplex_lie
/--
info: 'TomDieck.exists_belowHomotopy_weylComplex_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exists_belowHomotopy_weylComplex_lie

#check @TomDieck.primaryObstructionLie
/--
info: 'TomDieck.primaryObstructionLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.primaryObstructionLie

#check @TomDieck.primaryObstruction_eq_lie
/--
info: 'TomDieck.primaryObstruction_eq_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.primaryObstruction_eq_lie

#check @TomDieck.display_II_4_2_lie
/--
info: 'TomDieck.display_II_4_2_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_4_2_lie

#check @TomDieck.display_II_4_3_lie
/--
info: 'TomDieck.display_II_4_3_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_4_3_lie

#check @TomDieck.unnumbered_II_4_p127_cells_lie
/--
info: 'TomDieck.unnumbered_II_4_p127_cells_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.unnumbered_II_4_p127_cells_lie

#check @TomDieck.assumption_II_4_10_iii_lie
/--
info: 'TomDieck.assumption_II_4_10_iii_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.assumption_II_4_10_iii_lie

#check @TomDieck.degree_II_4_10_lie
/--
info: 'TomDieck.degree_II_4_10_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.degree_II_4_10_lie

#check @TomDieck.orientation_II_4_10_lie
/--
info: 'TomDieck.orientation_II_4_10_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.orientation_II_4_10_lie

#check @TomDieck.theorem_II_4_11_i_lie
/--
info: 'TomDieck.theorem_II_4_11_i_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_II_4_11_i_lie

#check @TomDieck.theorem_II_4_11_ii_lie
/--
info: 'TomDieck.theorem_II_4_11_ii_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_II_4_11_ii_lie

#check @TomDieck.theorem_II_4_11_iii_lie
/--
info: 'TomDieck.theorem_II_4_11_iii_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_II_4_11_iii_lie

#check @TomDieck.theorem_II_4_11_iv_lie
/--
info: 'TomDieck.theorem_II_4_11_iv_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_II_4_11_iv_lie

#check @TomDieck.remark_II_4_11_i_lie
/--
info: 'TomDieck.remark_II_4_11_i_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.remark_II_4_11_i_lie

#check @TomDieck.remark_II_4_11_ii_lie
/--
info: 'TomDieck.remark_II_4_11_ii_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.remark_II_4_11_ii_lie

#check @TomDieck.comparison_II_4_10_lie
/--
info: 'TomDieck.comparison_II_4_10_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.comparison_II_4_10_lie

#check @TomDieck.comparison_II_4_11_lie
/--
info: 'TomDieck.comparison_II_4_11_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.comparison_II_4_11_lie

#check @TomDieck.lemma_II_4_15_lie
/--
info: 'TomDieck.lemma_II_4_15_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.lemma_II_4_15_lie

#check @TomDieck.display_II_4_16_lie
/--
info: 'TomDieck.display_II_4_16_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_4_16_lie

#check @TomDieck.proposition_II_4_18_lie
/--
info: 'TomDieck.proposition_II_4_18_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_II_4_18_lie

#check @TomDieck.support_II_4_19_lie
/--
info: 'TomDieck.support_II_4_19_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.support_II_4_19_lie

#check @TomDieck.theorem_II_4_19_i_lie
/--
info: 'TomDieck.theorem_II_4_19_i_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_II_4_19_i_lie

#check @TomDieck.theorem_II_4_19_ii_lie
/--
info: 'TomDieck.theorem_II_4_19_ii_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_II_4_19_ii_lie

#check @TomDieck.theorem_II_4_19_exponent_lie
/--
info: 'TomDieck.theorem_II_4_19_exponent_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.theorem_II_4_19_exponent_lie

#check @TomDieck.comparison_II_4_19_lie
/--
info: 'TomDieck.comparison_II_4_19_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.comparison_II_4_19_lie
