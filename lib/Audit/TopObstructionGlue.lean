module

import TopComb.TopObstruction.Glue
import TopComb.TopObstruction.Horn

/-!
# Axiom audit for equivariant gluing and extension across a simplex

Local and equivariant extension steps for arXiv:1502.02975, Theorem 6.3.
-/

#check @TopComb.TopObstruction.embed_comp
#check @TopComb.TopObstruction.embed_smul
#check @TopComb.TopObstruction.embed_injective
#check @TopComb.TopObstruction.embed_mem_skel
#check @TopComb.TopObstruction.mem_skel_succ_iff
#check @TopComb.TopObstruction.glue_step
#check @TopComb.TopObstruction.mem_rim_iff
#check @TopComb.TopObstruction.extend_rim
#check @TopComb.TopObstruction.homotopic_agree_horn

/--
info: 'TopComb.TopObstruction.embed_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.embed_comp

/--
info: 'TopComb.TopObstruction.embed_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.embed_smul

/--
info: 'TopComb.TopObstruction.embed_injective' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.embed_injective

/--
info: 'TopComb.TopObstruction.embed_mem_skel' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.embed_mem_skel

/--
info: 'TopComb.TopObstruction.mem_skel_succ_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.mem_skel_succ_iff

/--
info: 'TopComb.TopObstruction.glue_step' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.glue_step

/--
info: 'TopComb.TopObstruction.mem_rim_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.mem_rim_iff

/--
info: 'TopComb.TopObstruction.extend_rim' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.extend_rim

/--
info: 'TopComb.TopObstruction.homotopic_agree_horn' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.homotopic_agree_horn
