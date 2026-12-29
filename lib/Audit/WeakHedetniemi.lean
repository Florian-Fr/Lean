import TopComb.WeakHedetniemi.Main

/-!
# Audit: products of graphs of large chromatic number with five colors

Results on the weak form of the conjecture of Hedetniemi, after S. Raanes, arXiv:2608.07818, with
the bound `5` (see also J. A. Zeiss, arXiv:2610.41977, Section 3.1), and the equivariant maps to the
3-sphere that are used in the proof.
-/

#check TopComb.KneserProducts.tensor
#check TopComb.WeakHedetniemi.generalizedBorsukGraph
#check TopComb.WeakHedetniemi.productChromaticNumbers
#check TopComb.WeakHedetniemi.poljakRodl

#check @TopComb.WeakHedetniemi.generalizedBorsukGraph.map

/-- info: 'TopComb.WeakHedetniemi.generalizedBorsukGraph.map' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.generalizedBorsukGraph.map

#check @TopComb.WeakHedetniemi.generalizedBorsukGraph.exists_hom_of_uniformContinuous

/-- info: 'TopComb.WeakHedetniemi.generalizedBorsukGraph.exists_hom_of_uniformContinuous' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.generalizedBorsukGraph.exists_hom_of_uniformContinuous

#check @TopComb.WeakHedetniemi.generalizedBorsukGraph.tensorHom

/-- info: 'TopComb.WeakHedetniemi.generalizedBorsukGraph.tensorHom' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.generalizedBorsukGraph.tensorHom

#check @TopComb.WeakHedetniemi.generalizedBorsukGraph.toBorsukGraph

/-- info: 'TopComb.WeakHedetniemi.generalizedBorsukGraph.toBorsukGraph' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.generalizedBorsukGraph.toBorsukGraph

#check @TopComb.WeakHedetniemi.not_colorable_generalizedBorsukGraph

/-- info: 'TopComb.WeakHedetniemi.not_colorable_generalizedBorsukGraph' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.not_colorable_generalizedBorsukGraph

#check @TopComb.WeakHedetniemi.not_colorable_generalizedBorsukGraph_smul

/-- info: 'TopComb.WeakHedetniemi.not_colorable_generalizedBorsukGraph_smul' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.not_colorable_generalizedBorsukGraph_smul

#check @TopComb.WeakHedetniemi.not_colorable_generalizedBorsukGraph_neg

/-- info: 'TopComb.WeakHedetniemi.not_colorable_generalizedBorsukGraph_neg' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.not_colorable_generalizedBorsukGraph_neg

#check @TopComb.WeakHedetniemi.exists_tensor_hom_borsukGraph

/-- info: 'TopComb.WeakHedetniemi.exists_tensor_hom_borsukGraph' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.exists_tensor_hom_borsukGraph

#check @TopComb.WeakHedetniemi.exists_finite_subgraph_not_colorable

/-- info: 'TopComb.WeakHedetniemi.exists_finite_subgraph_not_colorable' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.exists_finite_subgraph_not_colorable

#check @TopComb.WeakHedetniemi.productChromaticNumbers_nonempty

/-- info: 'TopComb.WeakHedetniemi.productChromaticNumbers_nonempty' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.productChromaticNumbers_nonempty

#check @TopComb.WeakHedetniemi.poljakRodl_mem

/-- info: 'TopComb.WeakHedetniemi.poljakRodl_mem' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.poljakRodl_mem

#check @TopComb.WeakHedetniemi.poljakRodl_le_self

/-- info: 'TopComb.WeakHedetniemi.poljakRodl_le_self' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.poljakRodl_le_self

#check @TopComb.WeakHedetniemi.poljakRodl_mono

/-- info: 'TopComb.WeakHedetniemi.poljakRodl_mono' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.poljakRodl_mono

#check @TopComb.WeakHedetniemi.poljakRodl_le_chromaticNumber

/-- info: 'TopComb.WeakHedetniemi.poljakRodl_le_chromaticNumber' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.poljakRodl_le_chromaticNumber

#check @TopComb.WeakHedetniemi.exists_map_complexSphere_prod

/-- info: 'TopComb.WeakHedetniemi.exists_map_complexSphere_prod' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.exists_map_complexSphere_prod

#check @TopComb.WeakHedetniemi.exists_tensor_colorable_five

/-- info: 'TopComb.WeakHedetniemi.exists_tensor_colorable_five' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.exists_tensor_colorable_five

#check @TopComb.WeakHedetniemi.poljakRodl_le_five

/-- info: 'TopComb.WeakHedetniemi.poljakRodl_le_five' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.poljakRodl_le_five

#check @TopComb.WeakHedetniemi.not_tendsto_poljakRodl

/-- info: 'TopComb.WeakHedetniemi.not_tendsto_poljakRodl' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.not_tendsto_poljakRodl

#check @TopComb.WeakHedetniemi.norm_twist_add_le

/-- info: 'TopComb.WeakHedetniemi.norm_twist_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.norm_twist_add_le

#check @TopComb.WeakHedetniemi.dist_sphereTwist_neg_le

/-- info: 'TopComb.WeakHedetniemi.dist_sphereTwist_neg_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.dist_sphereTwist_neg_le

#check @TopComb.WeakHedetniemi.le_dist_sphereTwist

/-- info: 'TopComb.WeakHedetniemi.le_dist_sphereTwist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.le_dist_sphereTwist

#check @TopComb.WeakHedetniemi.exists_nullhomotopic_commuting_twist

/-- info: 'TopComb.WeakHedetniemi.exists_nullhomotopic_commuting_twist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.exists_nullhomotopic_commuting_twist

#check @TopComb.WeakHedetniemi.exists_map_commuting_of_nullhomotopic

/-- info: 'TopComb.WeakHedetniemi.exists_map_commuting_of_nullhomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.exists_map_commuting_of_nullhomotopic

#check @TopComb.WeakHedetniemi.exists_map_commuting_twist

/-- info: 'TopComb.WeakHedetniemi.exists_map_commuting_twist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.exists_map_commuting_twist

#check @TopComb.WeakHedetniemi.exists_map_dist

/-- info: 'TopComb.WeakHedetniemi.exists_map_dist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.exists_map_dist

#check @TopComb.WeakHedetniemi.exists_map_prod_dist

/-- info: 'TopComb.WeakHedetniemi.exists_map_prod_dist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakHedetniemi.exists_map_prod_dist
