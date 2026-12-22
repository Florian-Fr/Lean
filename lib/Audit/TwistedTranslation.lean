module

import TopComb.TransformationGroups.TwistedTranslation

/-!
# Axiom audit for extension of the twisted translation function

T. tom Dieck, *Transformation Groups*, Chapter I, §8.
-/

#check @TopComb.IsOrthogonalNeighborhoodRetract.exists_extension
/--
info: 'TopComb.IsOrthogonalNeighborhoodRetract.exists_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrthogonalNeighborhoodRetract.exists_extension

#check @TopComb.TwistedBundle.isPretransitive_translationAction
/--
info: 'TopComb.TwistedBundle.isPretransitive_translationAction' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.isPretransitive_translationAction

#check @TopComb.TwistedBundle.continuousSMul_translationAction
/--
info: 'TopComb.TwistedBundle.continuousSMul_translationAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuousSMul_translationAction

#check @TopComb.IsTwistedBundle.continuousSMul_pairAction
/--
info: 'TopComb.IsTwistedBundle.continuousSMul_pairAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.continuousSMul_pairAction

#check @TopComb.IsTwistedBundle.smul_translation_pair
/--
info: 'TopComb.IsTwistedBundle.smul_translation_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.smul_translation_pair

#check @TopComb.IsTwistedBundle.exists_translation_extension
/--
info: 'TopComb.IsTwistedBundle.exists_translation_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.exists_translation_extension
