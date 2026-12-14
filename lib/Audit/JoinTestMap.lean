import TopComb.Tverberg.JoinTestMap

/-! # Axiom audit: the join test map

Axiom audit of the test map on the join `(Δ_n)^{*p}` of copies of a simplex and of the faces with
meeting images it gives from a `ℤ/p`-space (`TopComb/Tverberg/JoinTestMap.lean`,
arXiv:2005.05251). It imports only the module it checks. For each main result (4 here), a
`#guard_msgs` check that its axioms are only `propext`, `Classical.choice` and `Quot.sound`. Run by
`scripts/verify.sh` as `lake env lean -DwarningAsError=true Audit/JoinTestMap.lean`. -/

#check TopComb.continuousOn_simplexJoinTestMap

/-- info: 'TopComb.continuousOn_simplexJoinTestMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.continuousOn_simplexJoinTestMap

#check TopComb.simplexJoinTestMap_tupAct

/-- info: 'TopComb.simplexJoinTestMap_tupAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.simplexJoinTestMap_tupAct

#check TopComb.imagesMeet_of_simplexJoinTestMap_eq

/-- info: 'TopComb.imagesMeet_of_simplexJoinTestMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.imagesMeet_of_simplexJoinTestMap_eq

#check TopComb.exists_imagesMeet_of_cyclic

/-- info: 'TopComb.exists_imagesMeet_of_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_imagesMeet_of_cyclic
