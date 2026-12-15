import TopComb.KTheory.BundleSum
import TopComb.KTheory.BundleRange

/-!
# Axiom audit of the finite-rank bundle bridge

Checks projection presentations and their range-bundle isomorphisms, independence of bundle
classes from the chosen presentation, isomorphism invariance, and the Whitney-sum and trivial
bundle formulas. Every checked result uses only `propext`, `Classical.choice`, and `Quot.sound`.
-/

#check @TopComb.KTheory.BundleBridge.exists_projectionPresentation

/--
info: 'TopComb.KTheory.BundleBridge.exists_projectionPresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.BundleBridge.exists_projectionPresentation

#check @TopComb.KTheory.BundleBridge.exists_iso_rangeCore

/--
info: 'TopComb.KTheory.BundleBridge.exists_iso_rangeCore' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.BundleBridge.exists_iso_rangeCore

#check @TopComb.KTheory.BundleBridge.ProjectionPresentation.rangeIso_hom_comp_rangeInclusion

/--
info: 'TopComb.KTheory.BundleBridge.ProjectionPresentation.rangeIso_hom_comp_rangeInclusion'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.BundleBridge.ProjectionPresentation.rangeIso_hom_comp_rangeInclusion

#check @TopComb.KTheory.IdemFamily.Equivalent.toVect_eq

/--
info: 'TopComb.KTheory.IdemFamily.Equivalent.toVect_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IdemFamily.Equivalent.toVect_eq

#check @TopComb.KTheory.BundleBridge.ProjectionPresentation.toVect_eq

/--
info: 'TopComb.KTheory.BundleBridge.ProjectionPresentation.toVect_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.BundleBridge.ProjectionPresentation.toVect_eq

#check @TopComb.KTheory.BundleBridge.ProjectionPresentation.toK_eq

/--
info: 'TopComb.KTheory.BundleBridge.ProjectionPresentation.toK_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.BundleBridge.ProjectionPresentation.toK_eq

#check @TopComb.KTheory.bundleToVect_eq

/--
info: 'TopComb.KTheory.bundleToVect_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bundleToVect_eq

#check @TopComb.KTheory.bundleToK_eq

/--
info: 'TopComb.KTheory.bundleToK_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bundleToK_eq

#check @TopComb.KTheory.bundleToVect_eq_of_iso

/--
info: 'TopComb.KTheory.bundleToVect_eq_of_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bundleToVect_eq_of_iso

#check @TopComb.KTheory.bundleToK_eq_of_iso

/--
info: 'TopComb.KTheory.bundleToK_eq_of_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bundleToK_eq_of_iso

#check @TopComb.KTheory.bundleToVect_whitneySum

/--
info: 'TopComb.KTheory.bundleToVect_whitneySum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bundleToVect_whitneySum

#check @TopComb.KTheory.bundleToK_whitneySum

/--
info: 'TopComb.KTheory.bundleToK_whitneySum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bundleToK_whitneySum

#check @TopComb.KTheory.bundleToVect_trivial

/--
info: 'TopComb.KTheory.bundleToVect_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bundleToVect_trivial

#check @TopComb.KTheory.bundleToK_trivial

/--
info: 'TopComb.KTheory.bundleToK_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bundleToK_trivial

