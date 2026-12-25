import TopComb.Kneser.SeparatedSets

/-!
# Almost stable Kneser hypergraphs: statement and axiom audit

The main results of F. Meunier, *The chromatic number of almost stable Kneser hypergraphs*
(arXiv:0912.4748).
-/

#check TopComb.IsSeparated

#check TopComb.familyChromatic_isSeparated_two
#check TopComb.familyChromatic_isSeparated_mul
#check TopComb.familyChromatic_isSeparated_two_pow_cardFactors
#check TopComb.kneserBoundOn_mul

/-- info: 'TopComb.familyChromatic_isSeparated_two' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_isSeparated_two

/-- info: 'TopComb.familyChromatic_isSeparated_mul' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_isSeparated_mul

/-- info: 'TopComb.familyChromatic_isSeparated_two_pow_cardFactors' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_isSeparated_two_pow_cardFactors

/-- info: 'TopComb.kneserBoundOn_mul' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kneserBoundOn_mul
