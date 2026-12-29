import TopComb.MaxPlus.Helly

/-! # Axiom audit for max-plus convexity, arXiv:0804.1361 -/

open TopComb.MaxPlus

#check TopComb.MaxPlus.scale

/-- info:
  'TopComb.MaxPlus.scale'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MaxPlus.scale

#check TopComb.MaxPlus.square

/-- info:
  'TopComb.MaxPlus.square'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MaxPlus.square

#check TopComb.MaxPlus.colorful

/-- info:
  'TopComb.MaxPlus.colorful'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MaxPlus.colorful

#check TopComb.MaxPlus.colorful_set

/-- info:
  'TopComb.MaxPlus.colorful_set'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MaxPlus.colorful_set

#check TopComb.MaxPlus.caratheodory

/-- info:
  'TopComb.MaxPlus.caratheodory'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MaxPlus.caratheodory

#check TopComb.MaxPlus.radon

/-- info:
  'TopComb.MaxPlus.radon'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MaxPlus.radon

#check TopComb.MaxPlus.helly

/-- info:
  'TopComb.MaxPlus.helly'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MaxPlus.helly

#check TopComb.MaxPlus.tverberg

/-- info:
  'TopComb.MaxPlus.tverberg'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MaxPlus.tverberg

#check TopComb.MaxPlus.sierksma

/-- info:
  'TopComb.MaxPlus.sierksma'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MaxPlus.sierksma
