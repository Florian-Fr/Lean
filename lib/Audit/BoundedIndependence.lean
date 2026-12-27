import TopComb.BoundedIndependence.BoundedDegree
import TopComb.BoundedIndependence.Chordal
import TopComb.BoundedIndependence.ClawFree
import TopComb.BoundedIndependence.CyclePowersHomology
import TopComb.BoundedIndependence.DodecahedralCopies
import TopComb.BoundedIndependence.DodecahedralHomology

/-! # Axiom audit of the library: Complexes of graphs with bounded independence number

Source: M. Kim, A. Lew, *Complexes of graphs with bounded independence number*, arXiv:1912.12605.
Each result is checked to depend on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/BoundedIndependence.lean`. The file imports only the modules of the results it checks, not
the root `TopComb`. -/

-- Theorem 1.1.
#check TopComb.Leray.IsCollapsible.exists_isRainbow_notMem

/-- info: 'TopComb.Leray.IsCollapsible.exists_isRainbow_notMem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.exists_isRainbow_notMem

-- Proposition 1.2.
#check TopComb.BoundedIndependence.rainbowIndepNumber_le_collapsibilityNumber_add_one

/-- info: 'TopComb.BoundedIndependence.rainbowIndepNumber_le_collapsibilityNumber_add_one'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedIndependence.rainbowIndepNumber_le_collapsibilityNumber_add_one

-- Theorem 1.5.
#check TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_of_isChordal

/-- info: 'TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_of_isChordal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_of_isChordal

-- Theorem 1.6.
#check TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_of_degree_le

/-- info: 'TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_of_degree_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_of_degree_le

-- Theorem 1.7.
#check TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_two_of_degree_le

/-- info: 'TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_two_of_degree_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_two_of_degree_le

-- Theorem 1.9.
#check TopComb.BoundedIndependence.IsClawFree.rainbowIndepNumber_le

/-- info: 'TopComb.BoundedIndependence.IsClawFree.rainbowIndepNumber_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedIndependence.IsClawFree.rainbowIndepNumber_le

-- The bound of 3.5.
#check TopComb.Leray.isCollapsible_of_isMissingFace_card_le

/-- info: 'TopComb.Leray.isCollapsible_of_isMissingFace_card_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isCollapsible_of_isMissingFace_card_le

-- The case of equality in 3.5.
#check TopComb.Leray.collapsibilityNumber_eq_iff_exists_finpartition

/-- info: 'TopComb.Leray.collapsibilityNumber_eq_iff_exists_finpartition' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.collapsibilityNumber_eq_iff_exists_finpartition

-- Links of collapsible complexes, 3.7.
#check TopComb.Leray.IsCollapsible.link

/-- info: 'TopComb.Leray.IsCollapsible.link' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.link

-- Proposition 7.1.
#check TopComb.BoundedIndependence.finrank_redHom_cyclePower

/-- info: 'TopComb.BoundedIndependence.finrank_redHom_cyclePower' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedIndependence.finrank_redHom_cyclePower

-- The rainbow numbers of powers of cycles.
#check TopComb.BoundedIndependence.rainbowIndepNumber_cyclePower

/-- info: 'TopComb.BoundedIndependence.rainbowIndepNumber_cyclePower' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedIndependence.rainbowIndepNumber_cyclePower

-- Proposition 7.2.
#check TopComb.BoundedIndependence.finrank_redHom_dodecahedralGraph

/-- info: 'TopComb.BoundedIndependence.finrank_redHom_dodecahedralGraph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedIndependence.finrank_redHom_dodecahedralGraph

-- The rainbow number of the dodecahedral graph.
#check TopComb.BoundedIndependence.rainbowIndepNumber_dodecahedralGraph

/-- info: 'TopComb.BoundedIndependence.rainbowIndepNumber_dodecahedralGraph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedIndependence.rainbowIndepNumber_dodecahedralGraph

-- The answer to Conjecture 1.4.
#check TopComb.BoundedIndependence.not_forall_isCollapsible_boundedIndepComplex

/-- info: 'TopComb.BoundedIndependence.not_forall_isCollapsible_boundedIndepComplex'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedIndependence.not_forall_isCollapsible_boundedIndepComplex

-- Theorem 7.3.
#check TopComb.BoundedIndependence.lerayNumber_boundedIndepComplex_disjointUnion

/-- info: 'TopComb.BoundedIndependence.lerayNumber_boundedIndepComplex_disjointUnion'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedIndependence.lerayNumber_boundedIndepComplex_disjointUnion

-- Corollary 7.5, the consequence for the collapsibility number.
#check TopComb.BoundedIndependence.lt_collapsibilityNumber_dodecahedralCopies

/-- info: 'TopComb.BoundedIndependence.lt_collapsibilityNumber_dodecahedralCopies'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedIndependence.lt_collapsibilityNumber_dodecahedralCopies

-- Proposition 7.6.
#check TopComb.BoundedIndependence.rainbowIndepNumber_sum_le

/-- info: 'TopComb.BoundedIndependence.rainbowIndepNumber_sum_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedIndependence.rainbowIndepNumber_sum_le

-- Proposition 7.4.
#check TopComb.BoundedIndependence.acyc_boundedIndepComplex_disjointUnion_iff

/-- info: 'TopComb.BoundedIndependence.acyc_boundedIndepComplex_disjointUnion_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedIndependence.acyc_boundedIndepComplex_disjointUnion_iff

-- Corollary 7.5.
#check TopComb.BoundedIndependence.le_lerayNumber_dodecahedralCopies

/-- info: 'TopComb.BoundedIndependence.le_lerayNumber_dodecahedralCopies'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedIndependence.le_lerayNumber_dodecahedralCopies

-- Theorem 1.6 for `Δ = 0`.
#check TopComb.BoundedIndependence.not_isCollapsible_boundedIndepComplex_bot

/-- info: 'TopComb.BoundedIndependence.not_isCollapsible_boundedIndepComplex_bot'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedIndependence.not_isCollapsible_boundedIndepComplex_bot

-- Section 7.2, collapsibility.
#check TopComb.BoundedIndependence.le_collapsibilityNumber_dodecahedralGraph

/-- info: 'TopComb.BoundedIndependence.le_collapsibilityNumber_dodecahedralGraph'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedIndependence.le_collapsibilityNumber_dodecahedralGraph
