import TopComb.LinearIsoperimetry.HyperbolicGroups

/-! Simple modifications of words and the linear isoperimetric inequality for hyperbolic groups. -/

#check @TopComb.LinearIsoperimetry.TransformsIn.trans
/--
info: 'TopComb.LinearIsoperimetry.TransformsIn.trans' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearIsoperimetry.TransformsIn.trans

#check @TopComb.LinearIsoperimetry.TransformsIn.symm
/--
info: 'TopComb.LinearIsoperimetry.TransformsIn.symm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearIsoperimetry.TransformsIn.symm

#check @TopComb.LinearIsoperimetry.TransformsIn.context
/--
info: 'TopComb.LinearIsoperimetry.TransformsIn.context' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearIsoperimetry.TransformsIn.context

#check @TopComb.LinearIsoperimetry.TransformsIn.change
/--
info: 'TopComb.LinearIsoperimetry.TransformsIn.change' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearIsoperimetry.TransformsIn.change

#check @TopComb.LinearIsoperimetry.TransformsIn.wordProd_eq
/--
info: 'TopComb.LinearIsoperimetry.TransformsIn.wordProd_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearIsoperimetry.TransformsIn.wordProd_eq

#check @TopComb.LinearIsoperimetry.IsPresentation.wordProd_eq_iff
/--
info: 'TopComb.LinearIsoperimetry.IsPresentation.wordProd_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearIsoperimetry.IsPresentation.wordProd_eq_iff

#check @TopComb.LinearIsoperimetry.isPresentation_iff_normalClosure
/--
info: 'TopComb.LinearIsoperimetry.isPresentation_iff_normalClosure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearIsoperimetry.isPresentation_iff_normalClosure

#check @TopComb.LinearIsoperimetry.IsPresentation.satisfiesLinearIsoperimetricInequality
/--
info: 'TopComb.LinearIsoperimetry.IsPresentation.satisfiesLinearIsoperimetricInequality'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearIsoperimetry.IsPresentation.satisfiesLinearIsoperimetricInequality

#check @TopComb.LinearIsoperimetry.exists_subword_of_four_point
/--
info: 'TopComb.LinearIsoperimetry.exists_subword_of_four_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearIsoperimetry.exists_subword_of_four_point

#check @TopComb.LinearIsoperimetry.transformsIn_of_exists_subword
/--
info: 'TopComb.LinearIsoperimetry.transformsIn_of_exists_subword' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearIsoperimetry.transformsIn_of_exists_subword

#check @TopComb.LinearIsoperimetry.exists_finite_relators
/--
info: 'TopComb.LinearIsoperimetry.exists_finite_relators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearIsoperimetry.exists_finite_relators

#check @TopComb.LinearIsoperimetry.exists_finite_isPresentation
/--
info: 'TopComb.LinearIsoperimetry.exists_finite_isPresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearIsoperimetry.exists_finite_isPresentation

#check
  @TopComb.LinearIsoperimetry.IsPresentation.satisfiesLinearIsoperimetricInequality_of_isHyperbolicGroup
/--
info: 'TopComb.LinearIsoperimetry.IsPresentation.satisfiesLinearIsoperimetricInequality_of_isHyperbolicGroup'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  TopComb.LinearIsoperimetry.IsPresentation.satisfiesLinearIsoperimetricInequality_of_isHyperbolicGroup
