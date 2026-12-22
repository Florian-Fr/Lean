module

import TopComb.Nerve.SignedPartition
import TopComb.MassPartition.DiagonalNerve

/-!
# Axiom audit for the poset of signed partitions

The intersection poset of the subspaces `x_s = ± x_r` of `(S^d)^k` (signed partitions without
zero block) is `(k − 3)`-connected (`Nerve/SignedPartition.lean`; the nerve-lemma half of the
claim `cohdim Z_{d,k} = (d − 1)k + 1` of arXiv:1502.02975, Section 6); in the triangulation of
`(S^d)^k`, the nerve of the cover of `Y^{>1}` by the subcomplexes `x_s = ± x_r` is
`(k − 3)`-connected, the intersections are products of spheres, and the subcomplex `L` of
`Y^{>1}` is `(k − 3)`-connected for `2 ≤ k ≤ d + 2` (`MassPartition/DiagonalNerve.lean`). Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Nerve.SignedPartition.isConnBelow_orderComplex
#check @TopComb.Nerve.SignedPartition.le_merge
#check @TopComb.Nerve.SignedPartition.restrict_merge
#check @TopComb.MassPartition.yVertex_rel
#check @TopComb.MassPartition.bot_lt_gen
#check @TopComb.MassPartition.isConnBelow_diagNerve
#check @TopComb.MassPartition.forall_holds_iff
#check @TopComb.MassPartition.isConnBelow_inter
#check @TopComb.MassPartition.isConnBelow_poly_lcx

/--
info: 'TopComb.Nerve.SignedPartition.isConnBelow_orderComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.SignedPartition.isConnBelow_orderComplex

/--
info: 'TopComb.Nerve.SignedPartition.le_merge' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.SignedPartition.le_merge

/--
info: 'TopComb.Nerve.SignedPartition.restrict_merge' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.SignedPartition.restrict_merge

/--
info: 'TopComb.MassPartition.yVertex_rel' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.yVertex_rel

/--
info: 'TopComb.MassPartition.bot_lt_gen' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.bot_lt_gen

/--
info: 'TopComb.MassPartition.isConnBelow_diagNerve' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isConnBelow_diagNerve

/--
info: 'TopComb.MassPartition.forall_holds_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.forall_holds_iff

/--
info: 'TopComb.MassPartition.isConnBelow_inter' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isConnBelow_inter

/--
info: 'TopComb.MassPartition.isConnBelow_poly_lcx' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isConnBelow_poly_lcx
