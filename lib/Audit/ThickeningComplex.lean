module

import TopComb.GromovHausdorff.RThickening
import TopComb.MetricThickening.Complex
import TopComb.MetricThickening.Mass
import TopComb.MetricThickening.RealizationComplex

/-! # Axiom audit of the library: metric thickenings of simplicial complexes

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ThickeningComplex.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

From the formalization of arXiv:1706.04876: `r`-thickenings and the Gromov–Hausdorff distance,
metric thickenings `K^m` of simplicial complexes (Lemmas 3.6, 3.7 and the continuity of Lemma 3.9),
the Vietoris–Rips and Čech complexes for both conventions (also as simplicial complexes containing
every vertex), push-forwards and the skeleta of finite laws, and the barycentric map from the weak
realization (Propositions 6.1 and 6.2). -/

#check TopComb.IsRThickening

#check TopComb.ComplexThickening

#check TopComb.IsRThickening.correspondenceEGHDist_le
/-- info: 'TopComb.IsRThickening.correspondenceEGHDist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRThickening.correspondenceEGHDist_le

#check TopComb.FiniteProbability.support_map
/-- info: 'TopComb.FiniteProbability.support_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.support_map

#check TopComb.FiniteProbability.linearExt_mix
/-- info: 'TopComb.FiniteProbability.linearExt_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.linearExt_mix

#check TopComb.FiniteProbability.dist_dirac_right
/-- info: 'TopComb.FiniteProbability.dist_dirac_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.dist_dirac_right

#check TopComb.FiniteProbability.le_mul_dist_of_forall_coupling
/-- info: 'TopComb.FiniteProbability.le_mul_dist_of_forall_coupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.le_mul_dist_of_forall_coupling

#check TopComb.FiniteProbability.lipschitzWith_map_of_lipschitzWith
/-- info: 'TopComb.FiniteProbability.lipschitzWith_map_of_lipschitzWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.lipschitzWith_map_of_lipschitzWith

#check TopComb.ComplexThickening.isometry_diracMap
/-- info: 'TopComb.ComplexThickening.isometry_diracMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexThickening.isometry_diracMap

#check TopComb.ComplexThickening.isRThickening_diracMap
/-- info: 'TopComb.ComplexThickening.isRThickening_diracMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexThickening.isRThickening_diracMap

#check TopComb.ComplexThickening.lipschitzWith_map
/-- info: 'TopComb.ComplexThickening.lipschitzWith_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexThickening.lipschitzWith_map

#check TopComb.ComplexThickening.continuous_mix_of_continuous
/-- info: 'TopComb.ComplexThickening.continuous_mix_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexThickening.continuous_mix_of_continuous

#check TopComb.dist_le_of_mem_cechLe
/-- info: 'TopComb.dist_le_of_mem_cechLe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dist_le_of_mem_cechLe

#check TopComb.vietorisRipsLeIsometryEquiv
/-- info: 'TopComb.vietorisRipsLeIsometryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vietorisRipsLeIsometryEquiv

#check TopComb.isEmpty_vietorisRipsLt
/-- info: 'TopComb.isEmpty_vietorisRipsLt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_vietorisRipsLt

#check TopComb.vietorisRipsLeZeroIsometryEquiv
/-- info: 'TopComb.vietorisRipsLeZeroIsometryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vietorisRipsLeZeroIsometryEquiv

#check TopComb.ComplexThickening.ofRealization_bijective
/-- info: 'TopComb.ComplexThickening.ofRealization_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexThickening.ofRealization_bijective

#check TopComb.ComplexThickening.continuous_ofRealization
/-- info: 'TopComb.ComplexThickening.continuous_ofRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexThickening.continuous_ofRealization

#check TopComb.ComplexThickening.realizationHomeomorph
/-- info: 'TopComb.ComplexThickening.realizationHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexThickening.realizationHomeomorph

#check TopComb.ComplexThickening.isHomeomorph_ofRealization
/-- info: 'TopComb.ComplexThickening.isHomeomorph_ofRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexThickening.isHomeomorph_ofRealization

#check TopComb.FiniteProbability.dist_map_map_le
/-- info: 'TopComb.FiniteProbability.dist_map_map_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.dist_map_map_le

#check TopComb.FiniteProbability.isOpen_lt_card_support
/-- info: 'TopComb.FiniteProbability.isOpen_lt_card_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.isOpen_lt_card_support

#check TopComb.exists_mem_vietorisRipsLtComplex
/-- info: 'TopComb.exists_mem_vietorisRipsLtComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_vietorisRipsLtComplex

#check TopComb.exists_mem_vietorisRipsLeComplex
/-- info: 'TopComb.exists_mem_vietorisRipsLeComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_vietorisRipsLeComplex

#check TopComb.vietorisRipsLtComplex

#check TopComb.vietorisRipsLeComplex

#check TopComb.cechLtComplex

#check TopComb.cechLeComplex
