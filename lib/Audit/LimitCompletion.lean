import TopComb.ScaffoldBounds.Lower
import TopComb.ScaffoldBounds.Hasse
import TopComb.ScaffoldBounds.Algorithms

/-! # Size and computation of initial scaffolds -/

#check TopComb.InitialScaffold.Grid.finite_minima
/-- info: 'TopComb.InitialScaffold.Grid.finite_minima' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.Grid.finite_minima

#check TopComb.InitialScaffold.Grid.finite_scaffold
/-- info: 'TopComb.InitialScaffold.Grid.finite_scaffold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.Grid.finite_scaffold

#check TopComb.InitialScaffold.Grid.arrow_bound
/-- info: 'TopComb.InitialScaffold.Grid.arrow_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.Grid.arrow_bound

#check TopComb.InitialScaffold.Grid.minima_le_arrows
/-- info: 'TopComb.InitialScaffold.Grid.minima_le_arrows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.Grid.minima_le_arrows

#check TopComb.InitialScaffold.Grid.arrows_le_linear
/-- info: 'TopComb.InitialScaffold.Grid.arrows_le_linear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.Grid.arrows_le_linear

#check TopComb.InitialScaffold.Grid.arrows_le_quadratic
/-- info: 'TopComb.InitialScaffold.Grid.arrows_le_quadratic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.Grid.arrows_le_quadratic

#check TopComb.InitialScaffold.Grid.exists_quadratic
/-- info: 'TopComb.InitialScaffold.Grid.exists_quadratic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.Grid.exists_quadratic

#check TopComb.InitialScaffold.Search.visit_spec
/-- info: 'TopComb.InitialScaffold.Search.visit_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.Search.visit_spec

#check TopComb.InitialScaffold.Search.scan_cost
/-- info: 'TopComb.InitialScaffold.Search.scan_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.Search.scan_cost

#check TopComb.InitialScaffold.Hasse.compute_spec
/-- info: 'TopComb.InitialScaffold.Hasse.compute_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.Hasse.compute_spec

#check TopComb.InitialScaffold.Grid.Valid.sources
/-- info: 'TopComb.InitialScaffold.Grid.Valid.sources' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.Grid.Valid.sources

#check TopComb.InitialScaffold.Sweep.batch_spec
/-- info: 'TopComb.InitialScaffold.Sweep.batch_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.Sweep.batch_spec

#check TopComb.InitialScaffold.Grid.presents_upset
/-- info: 'TopComb.InitialScaffold.Grid.presents_upset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.Grid.presents_upset

#check TopComb.InitialScaffold.Grid.presents_extrema
/-- info: 'TopComb.InitialScaffold.Grid.presents_extrema' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.Grid.presents_extrema

#check TopComb.InitialScaffold.Grid.general_spec
/-- info: 'TopComb.InitialScaffold.Grid.general_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.Grid.general_spec

#check TopComb.InitialScaffold.Grid.fast_spec
/-- info: 'TopComb.InitialScaffold.Grid.fast_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.Grid.fast_spec
