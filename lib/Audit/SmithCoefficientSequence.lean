module

import TopComb.Smith.CoefficientSequence

/-!
# Axiom audit for the coefficient sequence on relative chains

The short exact sequence `0 → C(K, L; ℤ) → C(K, L; ℤ) → C(K, L; 𝔽_p) → 0`
(`Smith/CoefficientSequence.lean`), used in Bredon's proof of Theorem III.5.4.
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Smith.modPChainComplex
#check @TopComb.Smith.reductionChainMap
#check @TopComb.Smith.coefficientShortComplex
#check @TopComb.Smith.modPHomologyIso

/--
info: 'TopComb.Smith.reduction_boundary' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.reduction_boundary

/--
info: 'TopComb.Smith.reductionChainMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.reductionChainMap

/--
info: 'TopComb.Smith.coefficientShortComplex_shortExact' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.coefficientShortComplex_shortExact

/--
info: 'TopComb.Smith.modPHomologyIso' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.modPHomologyIso

/--
info: 'TopComb.Smith.surjective_smul_of_subsingleton_modP' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.surjective_smul_of_subsingleton_modP
