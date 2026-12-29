import TopComb.Kneser.IntersectingPartition
import TopComb.Kneser.IntersectingStable

/-! # Axiom audit for partitions into r-wise intersecting families, arXiv:2107.12741 -/

#check TopComb.hypergraphVertexColorable_iff_exists_rWiseIntersecting

/-- info:
  'TopComb.hypergraphVertexColorable_iff_exists_rWiseIntersecting'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hypergraphVertexColorable_iff_exists_rWiseIntersecting

#check TopComb.isLeast_rWiseIntersectingPartition

/-- info:
  'TopComb.isLeast_rWiseIntersectingPartition'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLeast_rWiseIntersectingPartition

#check @TopComb.le_of_rWiseIntersecting_of_prime

/-- info:
  'TopComb.le_of_rWiseIntersecting_of_prime'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_of_rWiseIntersecting_of_prime

#check @TopComb.IsStable.isTransversal_blockOf

/-- info:
  'TopComb.IsStable.isTransversal_blockOf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStable.isTransversal_blockOf

#check @TopComb.le_of_rWiseIntersecting_of_two_pow

/-- info:
  'TopComb.le_of_rWiseIntersecting_of_two_pow'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_of_rWiseIntersecting_of_two_pow
