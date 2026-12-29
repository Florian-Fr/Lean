import TopComb.TopologicalPach.Lower
import TopComb.TopologicalPach.Upper

/-! # Axiom audit for the topological Pach number, arXiv:1610.05053 -/

open TopComb.TopologicalPach

#check TopComb.TopologicalPach.guaranteed_number

/-- info:
  'TopComb.TopologicalPach.guaranteed_number'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.guaranteed_number

#check TopComb.TopologicalPach.ideal_map

/-- info:
  'TopComb.TopologicalPach.ideal_map'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.ideal_map

#check TopComb.TopologicalPach.lattice_bound

/-- info:
  'TopComb.TopologicalPach.lattice_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.lattice_bound

#check TopComb.TopologicalPach.field_bound

/-- info:
  'TopComb.TopologicalPach.field_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.field_bound

#check TopComb.TopologicalPach.upper

/-- info:
  'TopComb.TopologicalPach.upper'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.upper

#check TopComb.TopologicalPach.transversal_overlap

/-- info:
  'TopComb.TopologicalPach.transversal_overlap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.transversal_overlap

#check TopComb.TopologicalPach.logarithmic_bound

/-- info:
  'TopComb.TopologicalPach.logarithmic_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.logarithmic_bound

#check TopComb.TopologicalPach.lower

/-- info:
  'TopComb.TopologicalPach.lower'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.lower
