import TopComb.Kneser.StableIdeal

/-!
# Ideals with the Nikodým property: statement and axiom audit

The main result of N. Alon, L. Drewnowski and T. Łuczak, *Stable Kneser hypergraphs and ideals in ℕ
with the Nikodým property* (2009): an ideal of subsets of `ℕ` that has the Nikodým property and is
not nonatomic.
-/

#check TopComb.HasNikodymProperty
#check TopComb.IsNonatomicIdeal
#check TopComb.HasPositiveSummability
#check TopComb.densityIdeal
#check TopComb.mem_densityIdeal_nat
#check TopComb.exists_bound_of_pointwise_bound
#check TopComb.hasNikodymProperty_densityIdeal
#check TopComb.HasNikodymProperty.hasPositiveSummability
#check TopComb.not_isNonatomicIdeal_densityIdeal
#check TopComb.StableIdeal.exists_window
#check TopComb.exists_not_isNonatomicIdeal_hasNikodymProperty

/-- info: 'TopComb.exists_bound_of_pointwise_bound' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_bound_of_pointwise_bound

/-- info: 'TopComb.hasNikodymProperty_densityIdeal' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasNikodymProperty_densityIdeal

/-- info: 'TopComb.HasNikodymProperty.hasPositiveSummability' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasNikodymProperty.hasPositiveSummability

/-- info: 'TopComb.not_isNonatomicIdeal_densityIdeal' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isNonatomicIdeal_densityIdeal

/-- info: 'TopComb.StableIdeal.exists_window' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableIdeal.exists_window

/-- info: 'TopComb.exists_not_isNonatomicIdeal_hasNikodymProperty' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_not_isNonatomicIdeal_hasNikodymProperty
