import TopComb.Corridor.Johnson

/-! # Axiom audit for corridors, arXiv:1603.06238 -/

open TopComb.Corridor

#check TopComb.Corridor.pure_diameter

/-- info:
  'TopComb.Corridor.pure_diameter'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Corridor.pure_diameter

#check TopComb.Corridor.singletons

/-- info:
  'TopComb.Corridor.singletons'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Corridor.singletons

#check TopComb.Corridor.double

/-- info:
  'TopComb.Corridor.double'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Corridor.double

#check TopComb.Corridor.pseudo_diameter

/-- info:
  'TopComb.Corridor.pseudo_diameter'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Corridor.pseudo_diameter

#check TopComb.Corridor.upper

/-- info:
  'TopComb.Corridor.upper'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Corridor.upper

#check TopComb.Corridor.all_large

/-- info:
  'TopComb.Corridor.all_large'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Corridor.all_large

#check TopComb.Corridor.johnson

/-- info:
  'TopComb.Corridor.johnson'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Corridor.johnson
