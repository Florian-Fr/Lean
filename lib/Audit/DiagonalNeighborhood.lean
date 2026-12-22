module

import TopComb.MassPartition.DiagonalNeighborhood

/-!
# Axiom audit for cofinal neighbourhoods of the signed diagonals

Section 6 of arXiv:1502.02975.
-/

#check @TopComb.FaceNeighborhood.homotopyEquiv
#check @TopComb.MassPartition.polyHomeomorphRealization
#check @TopComb.MassPartition.diagonalHomeomorph
#check @TopComb.MassPartition.exists_compact_superset_isConnBelow

/--
info: 'TopComb.FaceNeighborhood.homotopyEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNeighborhood.homotopyEquiv

/--
info: 'TopComb.MassPartition.polyHomeomorphRealization' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.polyHomeomorphRealization

/--
info: 'TopComb.MassPartition.diagonalHomeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.diagonalHomeomorph

/--
info: 'TopComb.MassPartition.exists_compact_superset_isConnBelow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_compact_superset_isConnBelow
