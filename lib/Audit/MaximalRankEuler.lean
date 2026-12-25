import TopComb.CW.FiniteCWTypeUniverse
import TopComb.CompactLie.MaximalRankEuler

/-!
# Axiom checks for the Euler characteristic of homogeneous spaces of maximal rank

Finite CW complexes in different universes, and the Euler characteristic of the quotient of a
compact Lie group by a closed subgroup that contains a maximal torus.
-/

#check TopComb.exists_cwComplex_ulift
/-- info: 'TopComb.exists_cwComplex_ulift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cwComplex_ulift

#check TopComb.eulerChar_eq_of_homotopyEquiv
/-- info: 'TopComb.eulerChar_eq_of_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_eq_of_homotopyEquiv

#check TopComb.eulerChar_eq_of_homeomorph
/-- info: 'TopComb.eulerChar_eq_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_eq_of_homeomorph

#check TopComb.exists_homeomorph_quotient_map
/-- info: 'TopComb.exists_homeomorph_quotient_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_quotient_map

#check TopComb.eulerChar_quotient_eq_relIndex_normalizer
/-- info: 'TopComb.eulerChar_quotient_eq_relIndex_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_quotient_eq_relIndex_normalizer
