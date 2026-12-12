import TopComb.MetricThickening.Measure

/-! Exact axiom guards for finite measure conversion and the first Wasserstein fidelity bridge. -/

#check TopComb.FiniteProbability.toMeasure
#check TopComb.FiniteProbability.ofMeasure
#check TopComb.FiniteProbability.weights_ofMeasure
#check TopComb.FiniteProbability.Coupling.toFiniteProbability
#check TopComb.FiniteProbability.Coupling.weights_toFiniteProbability
#check TopComb.FiniteProbability.Coupling.toMeasure
#check TopComb.FiniteProbability.Coupling.ofMeasure
#check TopComb.MetricThickening.toMeasure

#check TopComb.FiniteProbability.toMeasure_apply

/-- info: 'TopComb.FiniteProbability.toMeasure_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.toMeasure_apply

#check TopComb.FiniteProbability.toMeasure_univ

/-- info: 'TopComb.FiniteProbability.toMeasure_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.toMeasure_univ

#check TopComb.FiniteProbability.toMeasure_dirac

/-- info: 'TopComb.FiniteProbability.toMeasure_dirac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.toMeasure_dirac

#check TopComb.FiniteProbability.toMeasure_map

/-- info: 'TopComb.FiniteProbability.toMeasure_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.toMeasure_map

#check TopComb.FiniteProbability.toMeasure_singleton

/-- info: 'TopComb.FiniteProbability.toMeasure_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.toMeasure_singleton

#check TopComb.FiniteProbability.toMeasure_injective

/-- info: 'TopComb.FiniteProbability.toMeasure_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.toMeasure_injective

#check TopComb.FiniteProbability.ae_mem_support

/-- info: 'TopComb.FiniteProbability.ae_mem_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.ae_mem_support

#check TopComb.FiniteProbability.aestronglyMeasurable

/-- info: 'TopComb.FiniteProbability.aestronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.aestronglyMeasurable

#check TopComb.FiniteProbability.lintegral_toMeasure

/-- info: 'TopComb.FiniteProbability.lintegral_toMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.lintegral_toMeasure

#check TopComb.FiniteProbability.singleton_eq_zero_of_notMem

/-- info: 'TopComb.FiniteProbability.singleton_eq_zero_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.singleton_eq_zero_of_notMem

#check TopComb.FiniteProbability.toMeasure_ofMeasure

/-- info: 'TopComb.FiniteProbability.toMeasure_ofMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.toMeasure_ofMeasure

#check TopComb.FiniteProbability.Coupling.map_fst_toFiniteProbability

/-- info: 'TopComb.FiniteProbability.Coupling.map_fst_toFiniteProbability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.Coupling.map_fst_toFiniteProbability

#check TopComb.FiniteProbability.Coupling.map_snd_toFiniteProbability

/-- info: 'TopComb.FiniteProbability.Coupling.map_snd_toFiniteProbability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.Coupling.map_snd_toFiniteProbability

#check TopComb.FiniteProbability.Coupling.isCoupling_toMeasure

/-- info: 'TopComb.FiniteProbability.Coupling.isCoupling_toMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.Coupling.isCoupling_toMeasure

#check TopComb.FiniteProbability.Coupling.ae_mem_support_product

/-- info: 'TopComb.FiniteProbability.Coupling.ae_mem_support_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.Coupling.ae_mem_support_product

#check TopComb.FiniteProbability.Coupling.toMeasure_ofMeasure

/-- info: 'TopComb.FiniteProbability.Coupling.toMeasure_ofMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.Coupling.toMeasure_ofMeasure

#check TopComb.FiniteProbability.Coupling.eLpNorm_toMeasure

/-- info: 'TopComb.FiniteProbability.Coupling.eLpNorm_toMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.Coupling.eLpNorm_toMeasure

#check TopComb.FiniteProbability.wassersteinEDist_toMeasure_ne_top

/-- info: 'TopComb.FiniteProbability.wassersteinEDist_toMeasure_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.wassersteinEDist_toMeasure_ne_top

#check TopComb.FiniteProbability.wassersteinEDist_toMeasure

/-- info: 'TopComb.FiniteProbability.wassersteinEDist_toMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.wassersteinEDist_toMeasure

#check TopComb.FiniteProbability.dist_eq_wassersteinEDist

/-- info: 'TopComb.FiniteProbability.dist_eq_wassersteinEDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.dist_eq_wassersteinEDist

#check TopComb.MetricThickening.toMeasure_dirac

/-- info: 'TopComb.MetricThickening.toMeasure_dirac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.toMeasure_dirac

#check TopComb.MetricThickening.toMeasure_singleton

/-- info: 'TopComb.MetricThickening.toMeasure_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.toMeasure_singleton

#check TopComb.MetricThickening.toMeasure_injective

/-- info: 'TopComb.MetricThickening.toMeasure_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.toMeasure_injective

#check TopComb.MetricThickening.ae_mem_support

/-- info: 'TopComb.MetricThickening.ae_mem_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.ae_mem_support

#check TopComb.MetricThickening.dist_eq_wassersteinEDist

/-- info: 'TopComb.MetricThickening.dist_eq_wassersteinEDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.dist_eq_wassersteinEDist
