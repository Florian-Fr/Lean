module

import TomDieck.ChapterI.Section2ManifoldsMore

/-!
# Audit: Chapter I, Section 2, real projective space and flag manifolds as manifolds

The axioms used by the manifold structures in (2.7) and (2.13) of T. tom Dieck, *Transformation
Groups*, Chapter I, Section 2.
-/

/-! ### `TomDieck.ChapterI.Section2ManifoldsMore` -/

#check @TomDieck.display_I_2_7_real_projective_manifold
/-- info: 'TomDieck.display_I_2_7_real_projective_manifold'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_I_2_7_real_projective_manifold

#check @TomDieck.display_I_2_7_real_projective_lines
/-- info: 'TomDieck.display_I_2_7_real_projective_lines'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_I_2_7_real_projective_lines

#check @TomDieck.display_I_2_7_real_projective_action
/-- info: 'TomDieck.display_I_2_7_real_projective_action'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_I_2_7_real_projective_action

#check @TomDieck.display_I_2_13_flagManifold
/-- info: 'TomDieck.display_I_2_13_flagManifold'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_I_2_13_flagManifold

#check @TomDieck.display_I_2_13_flagAction
/-- info: 'TomDieck.display_I_2_13_flagAction'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_I_2_13_flagAction
