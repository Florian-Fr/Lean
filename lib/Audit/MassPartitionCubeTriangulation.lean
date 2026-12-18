module

import TopComb.MassPartition.FreeMaps

/-!
# Axiom audit for the triangulation of `(S^d)^k` with `Y^{>1}` a subcomplex

The product theorem for order complexes (`Nerve/ProductChains.lean`: a point of `|Δ(P^κ)|` is
determined by its marginals, and every family of points of `|Δ(P)|` is a family of marginals) and
the `W_k`-equivariant triangulation `|Δ((V^{d+1} ∖ 0)^k)| ≃ₜ (S^d)^k` in which `Y_{d,k}^{>1}`
is a subcomplex (`MassPartition/CubeTriangulation.lean`; step 1 of the plan for Theorem 6.1 of
arXiv:1502.02975); the map from the complement of a subcomplex to the order complex of the remaining
faces (`Nerve/ComplementDual.lean`) and the resulting `W_k`-map `Z_{d,k} → |Δ(T ∖ L)|`
(`MassPartition/FreeComplex.lean`, step 2); the equivariant collapse of top faces
(`Nerve/Collapse.lean`) and the codimension-one `W_k`-spine of `Δ(T ∖ L)`
(`MassPartition/Spine.lean`, step 3); the `W_k`-maps `Z_{d,k} → S(U_k^{⊕j})` for
`dk ≤ (2^k − 1) j` (`MassPartition/FreeMaps.lean`). Every guarded axiom list is contained in `[propext, Classical.choice,
Quot.sound]`.
-/

#check @TopComb.ProductChains.eq_of_marg_eq
#check @TopComb.ProductChains.exists_marg_eq
#check @TopComb.MassPartition.triHomeo
#check @TopComb.MassPartition.triHomeo_pAct
#check @TopComb.MassPartition.xi_eq_or_iff
#check @TopComb.MassPartition.mem_freeConfig_triHomeo_iff
#check @TopComb.ComplementDual.dual_mem_realization
#check @TopComb.ComplementDual.dual_pAct
#check @TopComb.MassPartition.smul_mem_freeS
#check @TopComb.MassPartition.freeMap_mem
#check @TopComb.MassPartition.continuousOn_freeMap
#check @TopComb.MassPartition.freeMap_wkAct

#check @TopComb.Collapse.exists_retraction
#check @TopComb.Collapse.exists_retraction_flags
#check @TopComb.MassPartition.eq_one_of_smul_eq
#check @TopComb.MassPartition.exists_spine
#check @TopComb.MassPartition.edgeCondition_toCx
#check @TopComb.MassPartition.exists_wkMap_of_le
/--
info: 'TopComb.ProductChains.eq_of_marg_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductChains.eq_of_marg_eq

/--
info: 'TopComb.ProductChains.exists_marg_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductChains.exists_marg_eq

/--
info: 'TopComb.MassPartition.triHomeo' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.triHomeo

/--
info: 'TopComb.MassPartition.triHomeo_pAct' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.triHomeo_pAct

/--
info: 'TopComb.MassPartition.xi_eq_or_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.xi_eq_or_iff

/--
info: 'TopComb.MassPartition.mem_freeConfig_triHomeo_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.mem_freeConfig_triHomeo_iff

/--
info: 'TopComb.ComplementDual.dual_mem_realization' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementDual.dual_mem_realization

/--
info: 'TopComb.ComplementDual.dual_pAct' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementDual.dual_pAct

/--
info: 'TopComb.MassPartition.smul_mem_freeS' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.smul_mem_freeS

/--
info: 'TopComb.MassPartition.freeMap_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.freeMap_mem

/--
info: 'TopComb.MassPartition.continuousOn_freeMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.continuousOn_freeMap

/--
info: 'TopComb.MassPartition.freeMap_wkAct' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.freeMap_wkAct

/--
info: 'TopComb.Collapse.exists_retraction' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collapse.exists_retraction

/--
info: 'TopComb.Collapse.exists_retraction_flags' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collapse.exists_retraction_flags

/--
info: 'TopComb.MassPartition.eq_one_of_smul_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.eq_one_of_smul_eq

/--
info: 'TopComb.MassPartition.exists_spine' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_spine

/--
info: 'TopComb.MassPartition.edgeCondition_toCx' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.edgeCondition_toCx

/--
info: 'TopComb.MassPartition.exists_wkMap_of_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_wkMap_of_le
