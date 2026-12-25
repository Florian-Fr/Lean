module

import KushkuleyBalanov.Chapter1.MetrizableFrontier
import KushkuleyBalanov.Chapter1.ProductDimension

/-! Axiom checks for Lemmas 1.3, 1.5, 1.6, 1.14 and Corollary 1.6. -/

#check @KushkuleyBalanov.lemma_1_3_metric
/--
info: 'KushkuleyBalanov.lemma_1_3_metric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_3_metric

#check @KushkuleyBalanov.lemma_1_5
/--
info: 'KushkuleyBalanov.lemma_1_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_5

#check @KushkuleyBalanov.lemma_1_6
/--
info: 'KushkuleyBalanov.lemma_1_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_6

#check @KushkuleyBalanov.lemma_1_6_countable
/--
info: 'KushkuleyBalanov.lemma_1_6_countable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_6_countable

#check @KushkuleyBalanov.lemma_1_14_closure_metric
/--
info: 'KushkuleyBalanov.lemma_1_14_closure_metric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_1_14_closure_metric

#check @KushkuleyBalanov.corollary_1_6_weyl
/--
info: 'KushkuleyBalanov.corollary_1_6_weyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_6_weyl

#check @KushkuleyBalanov.corollary_1_6
/--
info: 'KushkuleyBalanov.corollary_1_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_1_6
