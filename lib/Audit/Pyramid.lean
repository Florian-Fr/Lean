import TopComb.Pyramid.Graphs

/-! # The Mayer–Vietoris pyramid and extended diagrams of metric graphs -/

#check TopComb.Pyramid.Frame.delta
/-- info: 'TopComb.Pyramid.Frame.delta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Frame.delta

#check TopComb.Pyramid.Frame.supported
/-- info: 'TopComb.Pyramid.Frame.supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Frame.supported

#check TopComb.Pyramid.Carries.coordinate
/-- info: 'TopComb.Pyramid.Carries.coordinate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Carries.coordinate

#check TopComb.Pyramid.Carries.comp
/-- info: 'TopComb.Pyramid.Carries.comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Carries.comp

#check TopComb.Pyramid.complete
/-- info: 'TopComb.Pyramid.complete' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.complete

#check TopComb.Pyramid.descend
/-- info: 'TopComb.Pyramid.descend' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.descend

#check TopComb.Pyramid.splice
/-- info: 'TopComb.Pyramid.splice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.splice

#check TopComb.Pyramid.image_part
/-- info: 'TopComb.Pyramid.image_part' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.image_part

#check TopComb.Pyramid.base
/-- info: 'TopComb.Pyramid.base' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.base

#check TopComb.Pyramid.connecting
/-- info: 'TopComb.Pyramid.connecting' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.connecting

#check TopComb.Pyramid.reflect
/-- info: 'TopComb.Pyramid.reflect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.reflect

#check TopComb.Pyramid.Bar.thin
/-- info: 'TopComb.Pyramid.Bar.thin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Bar.thin

#check TopComb.Pyramid.Bar.convex
/-- info: 'TopComb.Pyramid.Bar.convex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Bar.convex

#check TopComb.Pyramid.Bar.shared
/-- info: 'TopComb.Pyramid.Bar.shared' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Bar.shared

#check TopComb.Pyramid.Bar.isolated
/-- info: 'TopComb.Pyramid.Bar.isolated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Bar.isolated

#check TopComb.Pyramid.Bar.rule
/-- info: 'TopComb.Pyramid.Bar.rule' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Bar.rule

#check TopComb.Pyramid.tile
/-- info: 'TopComb.Pyramid.tile' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.tile

#check TopComb.Pyramid.Rows.corner
/-- info: 'TopComb.Pyramid.Rows.corner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Rows.corner

#check TopComb.Pyramid.Rows.left
/-- info: 'TopComb.Pyramid.Rows.left' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Rows.left

#check TopComb.Pyramid.Rows.right
/-- info: 'TopComb.Pyramid.Rows.right' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Rows.right

#check TopComb.Pyramid.endpoints
/-- info: 'TopComb.Pyramid.endpoints' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.endpoints

#check TopComb.Pyramid.sweep_fits
/-- info: 'TopComb.Pyramid.sweep_fits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.sweep_fits

#check TopComb.Pyramid.quotient_part
/-- info: 'TopComb.Pyramid.quotient_part' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.quotient_part

#check TopComb.Pyramid.adjust
/-- info: 'TopComb.Pyramid.adjust' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.adjust

#check TopComb.Pyramid.Bar.rel_convex
/-- info: 'TopComb.Pyramid.Bar.rel_convex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Bar.rel_convex

#check TopComb.Pyramid.Grid.kernel_label
/-- info: 'TopComb.Pyramid.Grid.kernel_label' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Grid.kernel_label

#check TopComb.Pyramid.Grid.rel_zero
/-- info: 'TopComb.Pyramid.Grid.rel_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Grid.rel_zero

#check TopComb.Pyramid.Grid.build
/-- info: 'TopComb.Pyramid.Grid.build' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Grid.build

#check TopComb.Pyramid.Grid.extend
/-- info: 'TopComb.Pyramid.Grid.extend' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Grid.extend

#check TopComb.Pyramid.Grid.Chain.relative_fits
/-- info: 'TopComb.Pyramid.Grid.Chain.relative_fits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Grid.Chain.relative_fits

#check TopComb.Pyramid.Grid.Chain.mixed
/-- info: 'TopComb.Pyramid.Grid.Chain.mixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Grid.Chain.mixed

#check TopComb.Pyramid.Bar.ordered
/-- info: 'TopComb.Pyramid.Bar.ordered' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Bar.ordered

#check TopComb.Pyramid.Bar.fold_endpoints
/-- info: 'TopComb.Pyramid.Bar.fold_endpoints' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Bar.fold_endpoints

#check TopComb.Pyramid.Bar.ordinary
/-- info: 'TopComb.Pyramid.Bar.ordinary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Bar.ordinary

#check TopComb.Pyramid.Bar.pairs
/-- info: 'TopComb.Pyramid.Bar.pairs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Bar.pairs

#check TopComb.Pyramid.Sample.pos_inj
/-- info: 'TopComb.Pyramid.Sample.pos_inj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Sample.pos_inj

#check TopComb.Pyramid.Sample.exists_pos
/-- info: 'TopComb.Pyramid.Sample.exists_pos' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Sample.exists_pos

#check TopComb.Pyramid.square
/-- info: 'TopComb.Pyramid.square' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.square

#check TopComb.Pyramid.interval
/-- info: 'TopComb.Pyramid.interval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.interval

#check TopComb.Pyramid.nonempty
/-- info: 'TopComb.Pyramid.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.nonempty

#check TopComb.Pyramid.extended_arrows
/-- info: 'TopComb.Pyramid.extended_arrows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.extended_arrows

#check TopComb.Pyramid.excludes
/-- info: 'TopComb.Pyramid.excludes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.excludes

#check TopComb.Pyramid.interior
/-- info: 'TopComb.Pyramid.interior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.interior

#check TopComb.Pyramid.regular_tiles
/-- info: 'TopComb.Pyramid.regular_tiles' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.regular_tiles

#check TopComb.Pyramid.correspondence
/-- info: 'TopComb.Pyramid.correspondence' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.correspondence

#check TopComb.Pyramid.sampled_pyramid
/-- info: 'TopComb.Pyramid.sampled_pyramid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.sampled_pyramid

#check TopComb.Pyramid.bijective_forget
/-- info: 'TopComb.Pyramid.bijective_forget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.bijective_forget

#check TopComb.Pyramid.zero_all
/-- info: 'TopComb.Pyramid.zero_all' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.zero_all

#check TopComb.Pyramid.split_label
/-- info: 'TopComb.Pyramid.split_label' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.split_label

#check TopComb.Pyramid.union_diagram
/-- info: 'TopComb.Pyramid.union_diagram' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.union_diagram

#check TopComb.Pyramid.Graph.graph_diagrams
/-- info: 'TopComb.Pyramid.Graph.graph_diagrams' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Graph.graph_diagrams

#check TopComb.Pyramid.Graph.metric_graph
/-- info: 'TopComb.Pyramid.Graph.metric_graph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pyramid.Graph.metric_graph
