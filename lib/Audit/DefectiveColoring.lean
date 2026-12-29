import TopComb.DefectiveColoring.Partition
import TopComb.DefectiveColoring.Sharpness

/-! # Axiom audit of the library: defective colourings of graphs without a complete minor

Source: K. Edwards, D. Y. Kang, J. Kim, S. Oum, P. Seymour, *A relative of Hadwiger's conjecture*,
SIAM J. Discrete Math. 29 (2015), 2385–2388, arXiv:1407.5236. Each result is checked to depend on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/DefectiveColoring.lean`. The file imports only the
modules of the results it checks, not the root `TopComb`. -/

-- Theorem 1.2, a partition into `t` sets of bounded degree.
#check TopComb.DefectiveColoring.exists_coloring_ncard_le

/-- info: 'TopComb.DefectiveColoring.exists_coloring_ncard_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectiveColoring.exists_coloring_ncard_le

-- Theorem 1.3, the number of sets is best possible.
#check TopComb.DefectiveColoring.exists_graph_forall_coloring

/-- info: 'TopComb.DefectiveColoring.exists_graph_forall_coloring' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectiveColoring.exists_graph_forall_coloring

-- Theorem 2.4, the bound in terms of the number of edges.
#check TopComb.DefectiveColoring.exists_coloring_ncard_lt

/-- info: 'TopComb.DefectiveColoring.exists_coloring_ncard_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectiveColoring.exists_coloring_ncard_lt

-- Theorem 2.3, vertices of small degree.
#check TopComb.DefectiveColoring.exists_ncard_neighborSet_lt

/-- info: 'TopComb.DefectiveColoring.exists_ncard_neighborSet_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectiveColoring.exists_ncard_neighborSet_lt

-- Theorem 2.2, stable sets of vertices with many neighbours.
#check TopComb.DefectiveColoring.ncard_edgeSet_induce_compl_add_ncard_le

/-- info: 'TopComb.DefectiveColoring.ncard_edgeSet_induce_compl_add_ncard_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectiveColoring.ncard_edgeSet_induce_compl_add_ncard_le

-- A linear bound for the number of edges.
#check TopComb.DefectiveColoring.two_mul_ncard_edgeSet_le

/-- info: 'TopComb.DefectiveColoring.two_mul_ncard_edgeSet_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectiveColoring.two_mul_ncard_edgeSet_le

-- The bound for the ratio of the numbers of edges and vertices.
#check TopComb.DefectiveColoring.hasEdgeBound_two_pow

/-- info: 'TopComb.DefectiveColoring.hasEdgeBound_two_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DefectiveColoring.hasEdgeBound_two_pow
