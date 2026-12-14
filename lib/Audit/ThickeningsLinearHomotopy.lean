module

import TopComb.MetricThickening.LinearHomotopy
import TopComb.MetricThickening.FewAtoms

/-! # Axiom audit of the library: linear homotopies in metric thickenings

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ThickeningsLinearHomotopy.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

From the formalization of arXiv:1907.06276: continuity of the linear
homotopy `(1 − s)μ + sν` in Vietoris–Rips metric thickenings (Lemma 3.9 of arXiv:1706.04876), and
compactness of closed sets of laws with a bounded number of atoms. -/

#check TopComb.FiniteProbability.dist_mix_mix_le
/-- info: 'TopComb.FiniteProbability.dist_mix_mix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.dist_mix_mix_le

#check TopComb.FiniteProbability.dist_mix_le_abs_sub
/-- info: 'TopComb.FiniteProbability.dist_mix_le_abs_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.dist_mix_le_abs_sub

#check TopComb.FiniteProbability.dist_mix_le
/-- info: 'TopComb.FiniteProbability.dist_mix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.dist_mix_le

#check TopComb.FiniteProbability.continuous_mix
/-- info: 'TopComb.FiniteProbability.continuous_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.continuous_mix

#check TopComb.MetricThickening.continuous_mix
/-- info: 'TopComb.MetricThickening.continuous_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.continuous_mix

#check TopComb.MetricThickening.continuous_mix_of_continuous
/-- info: 'TopComb.MetricThickening.continuous_mix_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.continuous_mix_of_continuous

#check TopComb.MetricThickening.linearHomotopy
/-- info: 'TopComb.MetricThickening.linearHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.linearHomotopy

#check TopComb.MetricThickening.compatible_dirac
/-- info: 'TopComb.MetricThickening.compatible_dirac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.compatible_dirac

#check TopComb.MetricThickening.mixPath
/-- info: 'TopComb.MetricThickening.mixPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.mixPath

#check TopComb.MetricThickening.pathConnectedSpace
/-- info: 'TopComb.MetricThickening.pathConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.pathConnectedSpace

#check TopComb.FiniteProbability.dist_simplexLaw_points_le
/-- info: 'TopComb.FiniteProbability.dist_simplexLaw_points_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.dist_simplexLaw_points_le

#check TopComb.FiniteProbability.dist_simplexLaw_weights_le
/-- info: 'TopComb.FiniteProbability.dist_simplexLaw_weights_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.dist_simplexLaw_weights_le

#check TopComb.MetricThickening.continuous_simplexLawThick
/-- info: 'TopComb.MetricThickening.continuous_simplexLawThick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.continuous_simplexLawThick

#check TopComb.MetricThickening.mem_range_simplexLawThick
/-- info: 'TopComb.MetricThickening.mem_range_simplexLawThick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.mem_range_simplexLawThick

#check TopComb.MetricThickening.isCompact_of_isClosed_of_card_support_le
/-- info: 'TopComb.MetricThickening.isCompact_of_isClosed_of_card_support_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.isCompact_of_isClosed_of_card_support_le
