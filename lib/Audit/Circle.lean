module

import TopComb.Circle.Separation
import TopComb.Circle.TrigMoment

/-! # Axiom audit of the library: separation on the circle and the trigonometric moment curve

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/Circle.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

From the formalizations of arXiv:2301.00246 (the separation step of Theorem 5.1) and
arXiv:2106.14677 (Lemma 2.1). -/

#check TopComb.Rips.circlePoint_surjective
/-- info: 'TopComb.Rips.circlePoint_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.circlePoint_surjective

#check TopComb.Circle.exists_signed_samples
/-- info: 'TopComb.Circle.exists_signed_samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.exists_signed_samples

#check TopComb.Circle.CircleTransitions.card_changes_le
/-- info: 'TopComb.Circle.CircleTransitions.card_changes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.CircleTransitions.card_changes_le

#check TopComb.Circle.CircleTransitions.exists_separator_of_samples
/-- info: 'TopComb.Circle.CircleTransitions.exists_separator_of_samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.CircleTransitions.exists_separator_of_samples

#check TopComb.Circle.circle_clique_separation
/-- info: 'TopComb.Circle.circle_clique_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.circle_clique_separation

#check TopComb.Circle.symTrigMoment_add_pi
/-- info: 'TopComb.Circle.symTrigMoment_add_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.symTrigMoment_add_pi

#check TopComb.Circle.prod_mem_span_trigGen
/-- info: 'TopComb.Circle.prod_mem_span_trigGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.prod_mem_span_trigGen

#check TopComb.Circle.exists_functional_symTrigMoment
/-- info: 'TopComb.Circle.exists_functional_symTrigMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.exists_functional_symTrigMoment

#check TopComb.Circle.zero_notMem_convexHull_symTrigMoment
/-- info: 'TopComb.Circle.zero_notMem_convexHull_symTrigMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.zero_notMem_convexHull_symTrigMoment

#check TopComb.Circle.smOnCircle_neg
/-- info: 'TopComb.Circle.smOnCircle_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.smOnCircle_neg

#check TopComb.Circle.smOnCircle_circlePoint
/-- info: 'TopComb.Circle.smOnCircle_circlePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.smOnCircle_circlePoint
