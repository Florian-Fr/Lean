import TopComb.CapCovering.Zones

/-! # Axiom audit for spherical cap covering, arXiv:2006.02192 -/

open TopComb.CapCovering

#check TopComb.CapCovering.angle_of_large_sum

/-- info:
  'TopComb.CapCovering.angle_of_large_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CapCovering.angle_of_large_sum

#check TopComb.CapCovering.margin

/-- info:
  'TopComb.CapCovering.margin'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CapCovering.margin

#check TopComb.CapCovering.farthest

/-- info:
  'TopComb.CapCovering.farthest'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CapCovering.farthest

#check TopComb.CapCovering.positive

/-- info:
  'TopComb.CapCovering.positive'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CapCovering.positive

#check TopComb.CapCovering.cover

/-- info:
  'TopComb.CapCovering.cover'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CapCovering.cover

#check TopComb.CapCovering.zone_iff

/-- info:
  'TopComb.CapCovering.zone_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CapCovering.zone_iff

#check TopComb.CapCovering.zones

/-- info:
  'TopComb.CapCovering.zones'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CapCovering.zones
