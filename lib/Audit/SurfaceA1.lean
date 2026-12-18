module

import TopComb.Manifold.Surface.A1HandleInduction
import TopComb.Manifold.Surface.A1SingleHandle

/-!
# Axiom audit for half A1 of the normal form of closed surfaces

`Manifold/Surface/A1HandleInduction.lean`: the induction over the handles of a Morse function
(`HandleClosed`, `HandleClosed.holds`) and the interface `HandleModelStatement`;
`Manifold/Surface/A1SingleHandle.lean`: family attachments split into single ones
(`SingleHandleClosed.handleClosed`) and the interface `SingleHandleModelStatement`. Both give
`SurfaceNormalFormStatement` (track SF of Theorem 1.7(b) of arXiv:2107.09816). Definitions are
guarded with `#check`; every guarded axiom list is `[propext, Classical.choice, Quot.sound]`.
-/
#check @TopComb.Surface.HandleClosed

#check @TopComb.Surface.HandleModelStatement

#check @TopComb.Surface.HandleClosed.finite_criticalValues

/--
info: 'TopComb.Surface.HandleClosed.finite_criticalValues' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.HandleClosed.finite_criticalValues

#check @TopComb.Surface.HandleClosed.isEmpty_sublevel

/--
info: 'TopComb.Surface.HandleClosed.isEmpty_sublevel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.HandleClosed.isEmpty_sublevel

#check @TopComb.Surface.HandleClosed.of_band

/--
info: 'TopComb.Surface.HandleClosed.of_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.HandleClosed.of_band

#check @TopComb.Surface.HandleClosed.exists_of_critical

/--
info: 'TopComb.Surface.HandleClosed.exists_of_critical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.HandleClosed.exists_of_critical

#check @TopComb.Surface.HandleClosed.sublevel

/--
info: 'TopComb.Surface.HandleClosed.sublevel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.HandleClosed.sublevel

#check @TopComb.Surface.HandleClosed.holds

/--
info: 'TopComb.Surface.HandleClosed.holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.HandleClosed.holds

#check @TopComb.Surface.surfaceNormalFormStatement_of_handleModelStatement

/--
info: 'TopComb.Surface.surfaceNormalFormStatement_of_handleModelStatement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.surfaceNormalFormStatement_of_handleModelStatement

#check @TopComb.Surface.SingleHandleClosed

#check @TopComb.Surface.SingleHandleModelStatement

#check @TopComb.Surface.injective_of_isPushout_sigma

/--
info: 'TopComb.Surface.injective_of_isPushout_sigma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.injective_of_isPushout_sigma

#check @TopComb.Surface.injective_desc_of_isPushout_sigma

/--
info: 'TopComb.Surface.injective_desc_of_isPushout_sigma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.injective_desc_of_isPushout_sigma

#check @TopComb.Surface.apply_eq_iff_of_isPushout_sigma

/--
info: 'TopComb.Surface.apply_eq_iff_of_isPushout_sigma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.apply_eq_iff_of_isPushout_sigma

#check @TopComb.Surface.exists_of_isPushout_sigma

/--
info: 'TopComb.Surface.exists_of_isPushout_sigma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_of_isPushout_sigma

#check @TopComb.Surface.SingleHandleClosed.handleClosed

/--
info: 'TopComb.Surface.SingleHandleClosed.handleClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.SingleHandleClosed.handleClosed

#check @TopComb.Surface.SingleHandleClosed.holds

/--
info: 'TopComb.Surface.SingleHandleClosed.holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.SingleHandleClosed.holds

#check @TopComb.Surface.handleModelStatement_of_singleHandleModelStatement

/--
info: 'TopComb.Surface.handleModelStatement_of_singleHandleModelStatement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.handleModelStatement_of_singleHandleModelStatement

#check @TopComb.Surface.surfaceNormalFormStatement_of_singleHandleModelStatement

/--
info: 'TopComb.Surface.surfaceNormalFormStatement_of_singleHandleModelStatement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.surfaceNormalFormStatement_of_singleHandleModelStatement
