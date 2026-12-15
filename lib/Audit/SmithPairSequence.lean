module

import TopComb.Smith.PairSequence

/-!
# Axiom audit for the sequence of a pair and the fixed complex in the orbit complex

`Smith/PairSequence.lean`: the short exact sequence `0 → C(K|S) → C(K) → C(K, K|S) → 0` and the
isomorphism `C(K^G) ≅ C(K*|fixed orbits)` (Bredon, p. 122).
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Smith.restrictSubcomplex
#check @TopComb.Smith.pairShortComplex
#check @TopComb.Smith.fixedComplexChainIso

/--
info: 'TopComb.Smith.pairShortComplex_shortExact' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.pairShortComplex_shortExact

/--
info: 'TopComb.Smith.fixedComplexChainIso' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedComplexChainIso

/--
info: 'TopComb.Smith.fixedComplexChainIso_hom_comp_pairInclusion' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedComplexChainIso_hom_comp_pairInclusion
