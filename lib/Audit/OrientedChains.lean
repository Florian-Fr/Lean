import TopComb.Simplicial.OrientedChains
/-! # Axiom audit of the library: oriented simplices and simplicial chain maps

Prints the main results of `TopComb/Simplicial/OrientedChains.lean` (oriented simplices of vertex
lists and their signs, the boundary of an oriented simplex, the signed chain maps of vertex maps,
reduced homology with induced maps and the Kronecker pairing, bases from dual families, and the
comparison of reduced simplicial homology with TauCeti's ordered chain complex and singular
homology), and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/OrientedChains.lean`.
The file imports only the module of the results it checks, not the root `TopComb`. -/

#check @TopComb.SetChain.oriented_of_not_nodup
/-- info: 'TopComb.SetChain.oriented_of_not_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.oriented_of_not_nodup

#check @TopComb.SetChain.oriented_of_pairwise
/-- info: 'TopComb.SetChain.oriented_of_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.oriented_of_pairwise

#check @TopComb.SetChain.oriented_sort
/-- info: 'TopComb.SetChain.oriented_sort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.oriented_sort

#check @TopComb.SetChain.oriented_swap
/-- info: 'TopComb.SetChain.oriented_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.oriented_swap

#check @TopComb.SetChain.oriented_append_cons
/-- info: 'TopComb.SetChain.oriented_append_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.oriented_append_cons

#check @TopComb.SetChain.oriented_append_pair
/-- info: 'TopComb.SetChain.oriented_append_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.oriented_append_pair

#check @TopComb.SetChain.oriented_flatten_perm
/-- info: 'TopComb.SetChain.oriented_flatten_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.oriented_flatten_perm

#check @TopComb.SetChain.oriented_flatten_swap
/-- info: 'TopComb.SetChain.oriented_flatten_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.oriented_flatten_swap

#check @TopComb.SetChain.bd_cone
/-- info: 'TopComb.SetChain.bd_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.bd_cone

#check @TopComb.SetChain.cone_cone_self
/-- info: 'TopComb.SetChain.cone_cone_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.cone_cone_self

#check @TopComb.SetChain.cone_bdFace_of_mem
/-- info: 'TopComb.SetChain.cone_bdFace_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.cone_bdFace_of_mem

#check @TopComb.SetChain.bd_cone_eq
/-- info: 'TopComb.SetChain.bd_cone_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.bd_cone_eq

#check @TopComb.SetChain.cone_apply_insert
/-- info: 'TopComb.SetChain.cone_apply_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.cone_apply_insert

#check @TopComb.SetChain.exists_of_cone_apply_ne_zero
/-- info: 'TopComb.SetChain.exists_of_cone_apply_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.exists_of_cone_apply_ne_zero

#check @TopComb.SetChain.oriented_apply_toFinset_eq_or
/-- info: 'TopComb.SetChain.oriented_apply_toFinset_eq_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.oriented_apply_toFinset_eq_or

#check @TopComb.SetChain.bd_oriented
/-- info: 'TopComb.SetChain.bd_oriented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.bd_oriented

#check @TopComb.SetChain.chainMap_oriented
/-- info: 'TopComb.SetChain.chainMap_oriented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.chainMap_oriented

#check @TopComb.SetChain.chainMap_comp
/-- info: 'TopComb.SetChain.chainMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.chainMap_comp

#check @TopComb.SetChain.chainMap_id
/-- info: 'TopComb.SetChain.chainMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.chainMap_id

#check @TopComb.SetChain.bd_chainMap
/-- info: 'TopComb.SetChain.bd_chainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.bd_chainMap

#check @TopComb.SetChain.supp_chainMap
/-- info: 'TopComb.SetChain.supp_chainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.supp_chainMap

#check @TopComb.SetChain.homClass_eq_zero_iff
/-- info: 'TopComb.SetChain.homClass_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.homClass_eq_zero_iff

#check @TopComb.SetChain.homClass_bd
/-- info: 'TopComb.SetChain.homClass_bd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.homClass_bd

#check @TopComb.SetChain.RedHom.map_homClass
/-- info: 'TopComb.SetChain.RedHom.map_homClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.RedHom.map_homClass

#check @TopComb.SetChain.RedHom.pairing_homClass
/-- info: 'TopComb.SetChain.RedHom.pairing_homClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.RedHom.pairing_homClass

#check @TopComb.SetChain.pair_bdFace
/-- info: 'TopComb.SetChain.pair_bdFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.pair_bdFace

#check @TopComb.SetChain.isCocycle_of_forall
/-- info: 'TopComb.SetChain.isCocycle_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.isCocycle_of_forall

#check @TopComb.linearIndependent_of_dual
/-- info: 'TopComb.linearIndependent_of_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearIndependent_of_dual

#check @TopComb.span_eq_top_of_dual
/-- info: 'TopComb.span_eq_top_of_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.span_eq_top_of_dual

#check @TopComb.SetChain.orderedHomologyLinearEquiv
/-- info: 'TopComb.SetChain.orderedHomologyLinearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.orderedHomologyLinearEquiv

#check @TopComb.SetChain.redHomSingularLinearEquiv
/-- info: 'TopComb.SetChain.redHomSingularLinearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.redHomSingularLinearEquiv
