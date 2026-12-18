import TopComb.Cohomology.PoincareDuality

/-! # Axiom audit of compactly supported Poincaré duality -/

#check TopComb.hasCompactSupportDuality_on_open
#check TopComb.hasCompactSupportDuality
#check TopComb.bijective_dualityMap
#check TopComb.poincareDualityIso

/-- info: 'TopComb.hasCompactSupportDuality_on_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCompactSupportDuality_on_open

/-- info: 'TopComb.hasCompactSupportDuality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCompactSupportDuality

/-- info: 'TopComb.bijective_dualityMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_dualityMap

/-- info: 'TopComb.poincareDualityIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poincareDualityIso
