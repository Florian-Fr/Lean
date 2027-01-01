import TopComb.RealChains.Patterns
import TopComb.RealChains.Witness
import TopComb.RealChainMetric.Main

/-! # Real chain complexes and the surface law -/

#check TopComb.RealChains.boundary_eq
/-- info: 'TopComb.RealChains.boundary_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.boundary_eq

#check TopComb.RealChains.boundary_last
/-- info: 'TopComb.RealChains.boundary_last' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.boundary_last

#check TopComb.RealChains.rank_at
/-- info: 'TopComb.RealChains.rank_at' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.rank_at

#check TopComb.RealChains.mem_ranks
/-- info: 'TopComb.RealChains.mem_ranks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.mem_ranks

#check TopComb.RealChains.feasible
/-- info: 'TopComb.RealChains.feasible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.feasible

#check TopComb.RealChains.included
/-- info: 'TopComb.RealChains.included' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.included

#check TopComb.RealChains.cycle_dim
/-- info: 'TopComb.RealChains.cycle_dim' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.cycle_dim

#check TopComb.RealChains.homology_dim
/-- info: 'TopComb.RealChains.homology_dim' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.homology_dim

#check TopComb.RealChains.graph_dim
/-- info: 'TopComb.RealChains.graph_dim' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.graph_dim

#check TopComb.RealChains.decompose
/-- info: 'TopComb.RealChains.decompose' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.decompose

#check TopComb.RealChains.adapted
/-- info: 'TopComb.RealChains.adapted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.adapted

#check TopComb.RealChains.right_inv
/-- info: 'TopComb.RealChains.right_inv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.right_inv

#check TopComb.RealChains.full_exists
/-- info: 'TopComb.RealChains.full_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.full_exists

#check TopComb.RealChains.range_pack
/-- info: 'TopComb.RealChains.range_pack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.range_pack

#check TopComb.RealChains.pack_mem
/-- info: 'TopComb.RealChains.pack_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.pack_mem

#check TopComb.RealChains.regular_open
/-- info: 'TopComb.RealChains.regular_open' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.regular_open

#check TopComb.RealChains.differentiable_pack
/-- info: 'TopComb.RealChains.differentiable_pack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.differentiable_pack

#check TopComb.RealChains.differentiable_unpack
/-- info: 'TopComb.RealChains.differentiable_unpack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.differentiable_unpack

#check TopComb.RealChains.rebuild
/-- info: 'TopComb.RealChains.rebuild' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.rebuild

#check TopComb.RealChains.right_inverse
/-- info: 'TopComb.RealChains.right_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.right_inverse

#check TopComb.RealChains.left_inverse
/-- info: 'TopComb.RealChains.left_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.left_inverse

#check TopComb.RealChains.chart_at
/-- info: 'TopComb.RealChains.chart_at' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.chart_at

#check TopComb.RealChains.exists_iff
/-- info: 'TopComb.RealChains.exists_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.exists_iff

#check TopComb.RealChains.count
/-- info: 'TopComb.RealChains.count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.count

#check TopComb.RealChains.upper
/-- info: 'TopComb.RealChains.upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.upper

#check TopComb.RealChains.dimension
/-- info: 'TopComb.RealChains.dimension' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.dimension

#check TopComb.RealChains.positive
/-- info: 'TopComb.RealChains.positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.positive

#check TopComb.RealChains.closed
/-- info: 'TopComb.RealChains.closed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.closed

#check TopComb.RealChains.countable
/-- info: 'TopComb.RealChains.countable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.countable

#check TopComb.RealChains.cover
/-- info: 'TopComb.RealChains.cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.cover

#check TopComb.RealChains.locus_dimension
/-- info: 'TopComb.RealChains.locus_dimension' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.locus_dimension

#check TopComb.RealChains.null_of_smaller
/-- info: 'TopComb.RealChains.null_of_smaller' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.null_of_smaller

#check TopComb.RealChains.surface_positive
/-- info: 'TopComb.RealChains.surface_positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.surface_positive

#check TopComb.RealChains.concentrated
/-- info: 'TopComb.RealChains.concentrated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.concentrated

#check TopComb.RealChains.probability
/-- info: 'TopComb.RealChains.probability' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.probability

#check TopComb.RealChains.surface_formula
/-- info: 'TopComb.RealChains.surface_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.surface_formula

#check TopComb.RealChains.dominated
/-- info: 'TopComb.RealChains.dominated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.dominated

#check TopComb.RealChains.support
/-- info: 'TopComb.RealChains.support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.support

#check TopComb.RealChains.ae_maximal
/-- info: 'TopComb.RealChains.ae_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.ae_maximal

#check TopComb.RealChains.positive_probability
/-- info: 'TopComb.RealChains.positive_probability' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.positive_probability

#check TopComb.RealChains.one
/-- info: 'TopComb.RealChains.one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.one

#check TopComb.RealChains.two
/-- info: 'TopComb.RealChains.two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.two

#check TopComb.RealChains.three
/-- info: 'TopComb.RealChains.three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.three

#check TopComb.RealChains.odd
/-- info: 'TopComb.RealChains.odd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.odd

#check TopComb.RealChains.even
/-- info: 'TopComb.RealChains.even' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.even

#check TopComb.RealChains.minimum
/-- info: 'TopComb.RealChains.minimum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.minimum

#check TopComb.RealChains.criterion
/-- info: 'TopComb.RealChains.criterion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.criterion

#check TopComb.RealChains.through_six
/-- info: 'TopComb.RealChains.through_six' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.through_six

#check TopComb.RealChains.counterexample
/-- info: 'TopComb.RealChains.counterexample' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.counterexample

#check TopComb.RealChains.seven_ae
/-- info: 'TopComb.RealChains.seven_ae' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.seven_ae

#check TopComb.RealChains.relative_open
/-- info: 'TopComb.RealChains.relative_open' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.relative_open

#check TopComb.RealChains.near_positive
/-- info: 'TopComb.RealChains.near_positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.near_positive

#check TopComb.RealChains.finite_image
/-- info: 'TopComb.RealChains.finite_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.finite_image

#check TopComb.RealChains.near_finite
/-- info: 'TopComb.RealChains.near_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.near_finite

#check TopComb.RealChains.patch
/-- info: 'TopComb.RealChains.patch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.patch

#check TopComb.RealChains.exists_law
/-- info: 'TopComb.RealChains.exists_law' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.exists_law

#check TopComb.RealChains.seven_law
/-- info: 'TopComb.RealChains.seven_law' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.seven_law

#check TopComb.RealChains.rank_of_mem
/-- info: 'TopComb.RealChains.rank_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.rank_of_mem

#check TopComb.RealChains.betti_of_mem
/-- info: 'TopComb.RealChains.betti_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.betti_of_mem

#check TopComb.RealChains.positive_iff
/-- info: 'TopComb.RealChains.positive_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.positive_iff

#check TopComb.RealChains.two_choices
/-- info: 'TopComb.RealChains.two_choices' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.two_choices

#check TopComb.RealChains.even_choices
/-- info: 'TopComb.RealChains.even_choices' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChains.even_choices

#check TopComb.RealChainMetric.coordinates
/-- info: 'TopComb.RealChainMetric.coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChainMetric.coordinates

#check TopComb.RealChainMetric.dimension_image
/-- info: 'TopComb.RealChainMetric.dimension_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChainMetric.dimension_image

#check TopComb.RealChainMetric.image_locus
/-- info: 'TopComb.RealChainMetric.image_locus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChainMetric.image_locus

#check TopComb.RealChainMetric.image_null
/-- info: 'TopComb.RealChainMetric.image_null' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChainMetric.image_null

#check TopComb.RealChainMetric.area_null
/-- info: 'TopComb.RealChainMetric.area_null' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChainMetric.area_null

#check TopComb.RealChainMetric.weighted_ac
/-- info: 'TopComb.RealChainMetric.weighted_ac' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChainMetric.weighted_ac

#check TopComb.RealChainMetric.pulled_apply
/-- info: 'TopComb.RealChainMetric.pulled_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChainMetric.pulled_apply

#check TopComb.RealChainMetric.probability
/-- info: 'TopComb.RealChainMetric.probability' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChainMetric.probability

#check TopComb.RealChainMetric.formula
/-- info: 'TopComb.RealChainMetric.formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChainMetric.formula

#check TopComb.RealChainMetric.dominated
/-- info: 'TopComb.RealChainMetric.dominated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChainMetric.dominated

#check TopComb.RealChainMetric.ae_maximal
/-- info: 'TopComb.RealChainMetric.ae_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChainMetric.ae_maximal

#check TopComb.RealChainMetric.support
/-- info: 'TopComb.RealChainMetric.support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChainMetric.support

#check TopComb.RealChainMetric.positive_probability
/-- info: 'TopComb.RealChainMetric.positive_probability' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChainMetric.positive_probability

#check TopComb.RealChainMetric.euclidean
/-- info: 'TopComb.RealChainMetric.euclidean' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealChainMetric.euclidean
