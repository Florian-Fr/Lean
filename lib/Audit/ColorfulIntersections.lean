import TopComb.ColorfulIntersections.Main
import TopComb.ColorfulIntersections.Transversal
import TopComb.ColorfulIntersections.HellyProjection
import TopComb.ColorfulIntersections.Optimality

/-! # Axiom audit of the library: Colorful intersections and Tverberg partitions

Source: M. G. Dobbins, A. F. Holmsen, D. Lee, *Colorful Intersections and Tverberg Partitions*,
arXiv:2403.14909. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/ColorfulIntersections.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- The connectivity of the join of finitely many spaces.
#check TopComb.connGE_iteratedJoin

/-- info: 'TopComb.connGE_iteratedJoin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_iteratedJoin

-- Theorem 1.1.
#check TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition

/-- info: 'TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition

-- Theorem 1.1 with the quotient.
#check TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition_of_div

/-- info:
  'TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition_of_div'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition_of_div

-- Corollary 1.5.
#check TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_transversal

/-- info: 'TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_transversal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_transversal

-- Corollary 1.5 for flats of dimension at most `r`.
#check TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_transversal_le

/-- info: 'TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_transversal_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_transversal_le

-- Three red and three blue sets in a space of dimension three.
#check TopComb.ColorfulIntersections.exists_line_transversal_of_three

/-- info: 'TopComb.ColorfulIntersections.exists_line_transversal_of_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulIntersections.exists_line_transversal_of_three

-- Remark 1.2, the flat transversal.
#check TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_transversal_of_projection

/-- info:
  'TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_transversal_of_projection'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_transversal_of_projection

-- Remark 1.2, the Tverberg partition.
#check
  TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition_of_projection

/-- info:
  'TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition_of_projection'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition_of_projection

-- Remark 1.2, as many families as dimensions.
#check
  TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition_of_card_eq_finrank

/-- info:
  'TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition_of_card_eq_finrank'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  TopComb.ColorfulIntersections.ColorfulIntersectionProperty.exists_hasTverbergPartition_of_card_eq_finrank

-- Remark 1.3.
#check TopComb.ColorfulIntersections.exists_colorful_not_hasTverbergPartition

/-- info: 'TopComb.ColorfulIntersections.exists_colorful_not_hasTverbergPartition'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulIntersections.exists_colorful_not_hasTverbergPartition
