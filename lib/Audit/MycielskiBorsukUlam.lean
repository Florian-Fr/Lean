import TopComb.Index.MycielskiBorsukUlam
import TopComb.Simplicial.FanColorings

/-! # Axiom audit: generalized Mycielski graphs and the Borsuk–Ulam theorem

T. Müller and M. Stehlík, *Generalised Mycielski graphs and the Borsuk–Ulam theorem*
(arXiv:1710.01072). -/

#check TopComb.mycielskiGraph_adj_rev

/--
info: 'TopComb.mycielskiGraph_adj_rev' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mycielskiGraph_adj_rev

#check TopComb.mycielskiGraph_adj_none_rev

/--
info: 'TopComb.mycielskiGraph_adj_none_rev' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mycielskiGraph_adj_none_rev

#check TopComb.IsIteratedMycielski.le_chromaticNumber

/--
info: 'TopComb.IsIteratedMycielski.le_chromaticNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsIteratedMycielski.le_chromaticNumber

#check TopComb.IsIteratedMycielski.chromaticNumber_eq

/--
info: 'TopComb.IsIteratedMycielski.chromaticNumber_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsIteratedMycielski.chromaticNumber_eq

#check TopComb.exists_isIteratedMycielski_almost_antipodal

/--
info: 'TopComb.exists_isIteratedMycielski_almost_antipodal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isIteratedMycielski_almost_antipodal

#check TopComb.exists_isIteratedMycielski_hom_borsukGraph

/--
info: 'TopComb.exists_isIteratedMycielski_hom_borsukGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isIteratedMycielski_hom_borsukGraph

#check TopComb.not_exists_odd_map_of_not_colorable

/--
info: 'TopComb.not_exists_odd_map_of_not_colorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_odd_map_of_not_colorable

#check TopComb.IsIteratedMycielski.not_colorable_of_not_exists_odd_map

/--
info: 'TopComb.IsIteratedMycielski.not_colorable_of_not_exists_odd_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsIteratedMycielski.not_colorable_of_not_exists_odd_map

#check TopComb.forall_le_chromaticNumber_iff_forall_not_exists_odd_map

/--
info: 'TopComb.forall_le_chromaticNumber_iff_forall_not_exists_odd_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_le_chromaticNumber_iff_forall_not_exists_odd_map

#check TopComb.not_exists_odd_map_sphere

/--
info: 'TopComb.not_exists_odd_map_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_odd_map_sphere

#check TopComb.CSTriangulation.odd_ncard_posAlternating

/--
info: 'TopComb.CSTriangulation.odd_ncard_posAlternating' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CSTriangulation.odd_ncard_posAlternating

#check TopComb.CSTriangulation.exists_complementary_edge_of_signs

/--
info: 'TopComb.CSTriangulation.exists_complementary_edge_of_signs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CSTriangulation.exists_complementary_edge_of_signs

#check TopComb.CSTriangulation.le_chromaticNumber_of_antisymmetric

/--
info: 'TopComb.CSTriangulation.le_chromaticNumber_of_antisymmetric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CSTriangulation.le_chromaticNumber_of_antisymmetric

#check TopComb.exists_chromaticNumber_borsukGraph_eq

/--
info: 'TopComb.exists_chromaticNumber_borsukGraph_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_chromaticNumber_borsukGraph_eq

#check TopComb.BoxComplex.coindexGE_mycielskiGraph

/--
info: 'TopComb.BoxComplex.coindexGE_mycielskiGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.coindexGE_mycielskiGraph
