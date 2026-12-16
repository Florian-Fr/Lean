import TopComb.Index.Dihedral.NonfreePart

/-!
# Axiom audit for `D₄`-maps on the non-free part

`D₄`-maps defined on the non-free part of `(Sⁿ)²` extend to `D₄`-maps on the whole product, and
the joins of two such maps are equivariantly homotopic on the non-free part of the join for
`n + 1 < 2m + e` (Proposition 6.2(a) of arXiv:2210.15423 in that range). The audit checks the
extension and the homotopy.
-/

#check @TopComb.Dihedral.IsD4Map.isD4MapOn
/--
info: 'TopComb.Dihedral.IsD4Map.isD4MapOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.IsD4Map.isD4MapOn

#check @TopComb.Dihedral.nonFreeDiag_mem
/--
info: 'TopComb.Dihedral.nonFreeDiag_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.nonFreeDiag_mem

#check @TopComb.Dihedral.nonFreeAnti_mem
/--
info: 'TopComb.Dihedral.nonFreeAnti_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.nonFreeAnti_mem

#check @TopComb.Dihedral.nonFreeExt_of_mem
/--
info: 'TopComb.Dihedral.nonFreeExt_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.nonFreeExt_of_mem

#check @TopComb.Dihedral.nonFreeExt_negAt
/--
info: 'TopComb.Dihedral.nonFreeExt_negAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.nonFreeExt_negAt

#check @TopComb.Dihedral.nonFreeExt_swap
/--
info: 'TopComb.Dihedral.nonFreeExt_swap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.nonFreeExt_swap

#check @TopComb.Dihedral.continuous_nonFreeExt
/--
info: 'TopComb.Dihedral.continuous_nonFreeExt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.continuous_nonFreeExt

#check @TopComb.Dihedral.isD4Map_nonFreeExt
/--
info: 'TopComb.Dihedral.isD4Map_nonFreeExt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.isD4Map_nonFreeExt

#check @TopComb.Dihedral.coordMap_nonFreeExt
/--
info: 'TopComb.Dihedral.coordMap_nonFreeExt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.coordMap_nonFreeExt

#check @TopComb.Dihedral.mem_zeroSet_nonFreeExt_iff
/--
info: 'TopComb.Dihedral.mem_zeroSet_nonFreeExt_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.mem_zeroSet_nonFreeExt_iff

#check @TopComb.Dihedral.joinMap_nonFreeExt
/--
info: 'TopComb.Dihedral.joinMap_nonFreeExt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.joinMap_nonFreeExt

#check @TopComb.Dihedral.exists_joinHomotopy_nonFreePart
/--
info: 'TopComb.Dihedral.exists_joinHomotopy_nonFreePart'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.exists_joinHomotopy_nonFreePart
