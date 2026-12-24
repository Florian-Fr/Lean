module

import TopComb.ClassifyingSpaces.FiniteSkeleta.CirclePeriodicity

/-! Axiom audit for the Borel cohomology of pairs of circle spaces in high degrees. -/

#check @TopComb.SequentialColimit.step

/-- info: 'TopComb.SequentialColimit.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialColimit.step

#check @TopComb.SequentialColimit.step_self

/-- info: 'TopComb.SequentialColimit.step_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialColimit.step_self

#check @TopComb.SequentialColimit.step_succ

/-- info: 'TopComb.SequentialColimit.step_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialColimit.step_succ

#check @TopComb.SequentialColimit.directedSystem_step

/-- info: 'TopComb.SequentialColimit.directedSystem_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialColimit.directedSystem_step

#check @TopComb.SequentialColimit.Colimit

/-- info: 'TopComb.SequentialColimit.Colimit' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialColimit.Colimit

#check @TopComb.SequentialColimit.ofZero

/-- info: 'TopComb.SequentialColimit.ofZero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialColimit.ofZero

#check @TopComb.SequentialColimit.surjective_ofZero

/-- info: 'TopComb.SequentialColimit.surjective_ofZero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialColimit.surjective_ofZero

#check @TopComb.SequentialColimit.injective_ofZero

/-- info: 'TopComb.SequentialColimit.injective_ofZero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialColimit.injective_ofZero

#check @TopComb.CirclePeriodicity.total

/-- info: 'TopComb.CirclePeriodicity.total' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePeriodicity.total

#check @TopComb.CirclePeriodicity.borelPair

/-- info: 'TopComb.CirclePeriodicity.borelPair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePeriodicity.borelPair

#check @TopComb.CirclePeriodicity.totalProj

/-- info: 'TopComb.CirclePeriodicity.totalProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePeriodicity.totalProj

#check @TopComb.CirclePeriodicity.bijective_totalProj

/-- info: 'TopComb.CirclePeriodicity.bijective_totalProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePeriodicity.bijective_totalProj

#check @TopComb.CirclePeriodicity.toJoin

/-- info: 'TopComb.CirclePeriodicity.toJoin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePeriodicity.toJoin

#check @TopComb.CirclePeriodicity.baseChern_eq_chern

/-- info: 'TopComb.CirclePeriodicity.baseChern_eq_chern' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePeriodicity.baseChern_eq_chern

#check @TopComb.CirclePeriodicity.mulT

/-- info: 'TopComb.CirclePeriodicity.mulT' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePeriodicity.mulT

#check @TopComb.CirclePeriodicity.exists_gysin

/-- info: 'TopComb.CirclePeriodicity.exists_gysin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePeriodicity.exists_gysin

#check @TopComb.CirclePeriodicity.high_degree

/-- info: 'TopComb.CirclePeriodicity.high_degree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePeriodicity.high_degree

#check @TopComb.CirclePeriodicity.Localized

/-- info: 'TopComb.CirclePeriodicity.Localized' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePeriodicity.Localized

#check @TopComb.CirclePeriodicity.toLocalized

/-- info: 'TopComb.CirclePeriodicity.toLocalized' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePeriodicity.toLocalized

#check @TopComb.CirclePeriodicity.high_degree_localization

/-- info: 'TopComb.CirclePeriodicity.high_degree_localization' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePeriodicity.high_degree_localization
