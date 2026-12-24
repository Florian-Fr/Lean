module

import TomDieck.ChapterI.Section2Manifolds

/-!
# Audit: Chapter I, Section 2, Grassmann manifolds and the metric of hyperbolic space

The axioms used by the manifold structures in (2.13) of T. tom Dieck, *Transformation Groups*,
Chapter I, Section 2.
-/

/-! ### `TomDieck.ChapterI.Section2Manifolds` -/

#check @TomDieck.display_I_2_13_grassmannManifold
/-- info: 'TomDieck.display_I_2_13_grassmannManifold'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_I_2_13_grassmannManifold

#check @TomDieck.display_I_2_13_grassmannAction
/-- info: 'TomDieck.display_I_2_13_grassmannAction'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_I_2_13_grassmannAction

#check @TomDieck.display_I_2_13_metric
/-- info: 'TomDieck.display_I_2_13_metric'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_I_2_13_metric

#check @TomDieck.display_I_2_13_isometryGroup
/-- info: 'TomDieck.display_I_2_13_isometryGroup'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_I_2_13_isometryGroup
