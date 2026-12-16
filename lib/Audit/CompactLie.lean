module

import TopComb.CompactLie.Orthogonal
import TopComb.CompactLie.LieBridge
import TopComb.CompactLie.Stabilizer

/-! # Axiom audit of the library: compact Lie groups as orthogonal groups

Prints the statements of `TopComb.CompactLie.Orthogonal`, `TopComb.CompactLie.LieBridge` and
`TopComb.CompactLie.Stabilizer` (Corollaries 0.4.4 and 0.4.5 and Theorems 0.5.1 and 0.5.2 of
Bredon's *Introduction to Compact Transformation Groups*) and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CompactLie.lean`. -/

#check TopComb.orthogonalHomOfIsUnitary
/-- info: 'TopComb.orthogonalHomOfIsUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalHomOfIsUnitary

#check TopComb.toEuclideanLin_orthogonalHomOfIsUnitary
/-- info: 'TopComb.toEuclideanLin_orthogonalHomOfIsUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toEuclideanLin_orthogonalHomOfIsUnitary

#check TopComb.continuous_orthogonalHomOfIsUnitary
/-- info: 'TopComb.continuous_orthogonalHomOfIsUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthogonalHomOfIsUnitary

#check TopComb.exists_orthogonalHom_of_contRepresentation
/-- info: 'TopComb.exists_orthogonalHom_of_contRepresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonalHom_of_contRepresentation

#check TopComb.exists_orthogonalHom_ker_subset
/-- info: 'TopComb.exists_orthogonalHom_ker_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonalHom_ker_subset

#check TopComb.exists_orthogonalHom_injective
/-- info: 'TopComb.exists_orthogonalHom_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonalHom_injective

#check TopComb.exists_isClosed_orthogonal_of_hasNoSmallSubgroups
/-- info: 'TopComb.exists_isClosed_orthogonal_of_hasNoSmallSubgroups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isClosed_orthogonal_of_hasNoSmallSubgroups

#check TopComb.isFiniteDimRealLieGroup_of_lieGroup
/-- info: 'TopComb.isFiniteDimRealLieGroup_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteDimRealLieGroup_of_lieGroup

#check TopComb.isFiniteDimRealLieGroup_of_isClosed
/-- info: 'TopComb.isFiniteDimRealLieGroup_of_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteDimRealLieGroup_of_isClosed

#check TopComb.isFiniteDimRealLieGroup_iff_exists_orthogonal
/-- info: 'TopComb.isFiniteDimRealLieGroup_iff_exists_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteDimRealLieGroup_iff_exists_orthogonal

#check TopComb.hasNoSmallSubgroups_iff_exists_orthogonal
/-- info: 'TopComb.hasNoSmallSubgroups_iff_exists_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasNoSmallSubgroups_iff_exists_orthogonal

#check TopComb.exists_orthogonalHom_stabilizer_eq_of_hasNoSmallSubgroups
/-- info: 'TopComb.exists_orthogonalHom_stabilizer_eq_of_hasNoSmallSubgroups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonalHom_stabilizer_eq_of_hasNoSmallSubgroups

#check TopComb.exists_orthogonalHom_stabilizer_eq
/-- info: 'TopComb.exists_orthogonalHom_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonalHom_stabilizer_eq

#check TopComb.exists_orthogonalHom_stabilizer_eq_of_lieGroup
/-- info: 'TopComb.exists_orthogonalHom_stabilizer_eq_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonalHom_stabilizer_eq_of_lieGroup
