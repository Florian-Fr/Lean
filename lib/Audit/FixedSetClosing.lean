module

import TopComb.FixedSetClosing.Main

/-! # Axiom audit of the library: closed manifolds from involutions of finite order

Prints the theorems of `TopComb/FixedSetClosing` on Bredon's *Introduction to Compact Transformation
Groups*, Theorem VI.8.3 (p. 340), and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/FixedSetClosing.lean`. -/

/-! ## `TopComb.FixedSetClosing.GraphGluing` -/

#check TopComb.FixedSetClosing.exists_openUnion
/-- info: 'TopComb.FixedSetClosing.exists_openUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_openUnion

#check IsLocalDiffeomorphAt.map_nhds_eq
/-- info: 'IsLocalDiffeomorphAt.map_nhds_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsLocalDiffeomorphAt.map_nhds_eq

#check TopComb.FixedSetClosing.IsOpenGluing.isOpenEmbedding₂
/-- info: 'TopComb.FixedSetClosing.IsOpenGluing.isOpenEmbedding₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsOpenGluing.isOpenEmbedding₂

#check TopComb.FixedSetClosing.IsOpenGluing.eq_of_eq
/-- info: 'TopComb.FixedSetClosing.IsOpenGluing.eq_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsOpenGluing.eq_of_eq

#check TopComb.FixedSetClosing.IsOpenGluing.injOn
/-- info: 'TopComb.FixedSetClosing.IsOpenGluing.injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsOpenGluing.injOn

#check TopComb.FixedSetClosing.IsOpenGluing.continuousOn₁
/-- info: 'TopComb.FixedSetClosing.IsOpenGluing.continuousOn₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsOpenGluing.continuousOn₁

#check TopComb.FixedSetClosing.IsOpenGluing.isOpen_image
/-- info: 'TopComb.FixedSetClosing.IsOpenGluing.isOpen_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsOpenGluing.isOpen_image

#check TopComb.FixedSetClosing.IsOpenGluing.isOpenEmbedding₁
/-- info: 'TopComb.FixedSetClosing.IsOpenGluing.isOpenEmbedding₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsOpenGluing.isOpenEmbedding₁

#check TopComb.FixedSetClosing.exists_isOpenGluing
/-- info: 'TopComb.FixedSetClosing.exists_isOpenGluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_isOpenGluing

/-! ## `TopComb.FixedSetClosing.HandleMap` -/

#check TopComb.FixedSetClosing.lt_sqrt_level
/-- info: 'TopComb.FixedSetClosing.lt_sqrt_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.lt_sqrt_level

#check TopComb.FixedSetClosing.sub_level_pos
/-- info: 'TopComb.FixedSetClosing.sub_level_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.sub_level_pos

#check TopComb.FixedSetClosing.add_level_pos
/-- info: 'TopComb.FixedSetClosing.add_level_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.add_level_pos

#check TopComb.FixedSetClosing.hasDerivAt_levelLog
/-- info: 'TopComb.FixedSetClosing.hasDerivAt_levelLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.hasDerivAt_levelLog

#check TopComb.FixedSetClosing.deriv_levelLog_neg
/-- info: 'TopComb.FixedSetClosing.deriv_levelLog_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.deriv_levelLog_neg

#check TopComb.FixedSetClosing.strictAntiOn_levelLog
/-- info: 'TopComb.FixedSetClosing.strictAntiOn_levelLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.strictAntiOn_levelLog

#check TopComb.FixedSetClosing.levelLog_neg
/-- info: 'TopComb.FixedSetClosing.levelLog_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.levelLog_neg

#check TopComb.FixedSetClosing.levelLog_zero
/-- info: 'TopComb.FixedSetClosing.levelLog_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.levelLog_zero

#check TopComb.FixedSetClosing.continuous_levelLog
/-- info: 'TopComb.FixedSetClosing.continuous_levelLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.continuous_levelLog

#check TopComb.FixedSetClosing.le_levelLog
/-- info: 'TopComb.FixedSetClosing.le_levelLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.le_levelLog

#check TopComb.FixedSetClosing.exists_levelLog_eq
/-- info: 'TopComb.FixedSetClosing.exists_levelLog_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_levelLog_eq

#check TopComb.FixedSetClosing.isOpen_handleDomain
/-- info: 'TopComb.FixedSetClosing.isOpen_handleDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.isOpen_handleDomain

#check TopComb.FixedSetClosing.handleRadius_sq
/-- info: 'TopComb.FixedSetClosing.handleRadius_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.handleRadius_sq

#check TopComb.FixedSetClosing.radicand_pos
/-- info: 'TopComb.FixedSetClosing.radicand_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.radicand_pos

#check TopComb.FixedSetClosing.handleRadius_pos
/-- info: 'TopComb.FixedSetClosing.handleRadius_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.handleRadius_pos

#check TopComb.FixedSetClosing.handleRadius_sub_pos
/-- info: 'TopComb.FixedSetClosing.handleRadius_sub_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.handleRadius_sub_pos

#check TopComb.FixedSetClosing.handleFactor_pos
/-- info: 'TopComb.FixedSetClosing.handleFactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.handleFactor_pos

#check TopComb.FixedSetClosing.contDiffAt_handleFactor
/-- info: 'TopComb.FixedSetClosing.contDiffAt_handleFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.contDiffAt_handleFactor

#check TopComb.FixedSetClosing.contDiffOn_handleMap
/-- info: 'TopComb.FixedSetClosing.contDiffOn_handleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.contDiffOn_handleMap

#check TopComb.FixedSetClosing.contDiffAt_handleMap
/-- info: 'TopComb.FixedSetClosing.contDiffAt_handleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.contDiffAt_handleMap

#check TopComb.FixedSetClosing.norm_snd_handleMap
/-- info: 'TopComb.FixedSetClosing.norm_snd_handleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.norm_snd_handleMap

#check TopComb.FixedSetClosing.handleRadius_neg
/-- info: 'TopComb.FixedSetClosing.handleRadius_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.handleRadius_neg

#check TopComb.FixedSetClosing.fst_handleMap_neg
/-- info: 'TopComb.FixedSetClosing.fst_handleMap_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.fst_handleMap_neg

#check TopComb.FixedSetClosing.snd_handleMap_neg
/-- info: 'TopComb.FixedSetClosing.snd_handleMap_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.snd_handleMap_neg

#check TopComb.FixedSetClosing.snd_handleMap_ne_zero
/-- info: 'TopComb.FixedSetClosing.snd_handleMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.snd_handleMap_ne_zero

#check TopComb.FixedSetClosing.snd_handleMap_eq_zero_iff
/-- info: 'TopComb.FixedSetClosing.snd_handleMap_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.snd_handleMap_eq_zero_iff

#check TopComb.FixedSetClosing.isOpen_handlePart
/-- info: 'TopComb.FixedSetClosing.isOpen_handlePart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.isOpen_handlePart

#check TopComb.FixedSetClosing.handlePart_subset
/-- info: 'TopComb.FixedSetClosing.handlePart_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.handlePart_subset

#check TopComb.FixedSetClosing.injOn_handleMap
/-- info: 'TopComb.FixedSetClosing.injOn_handleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.injOn_handleMap

#check TopComb.FixedSetClosing.injective_fderiv_handleMap
/-- info: 'TopComb.FixedSetClosing.injective_fderiv_handleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.injective_fderiv_handleMap

#check TopComb.FixedSetClosing.exists_handleMap_of_pos
/-- info: 'TopComb.FixedSetClosing.exists_handleMap_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_handleMap_of_pos

#check TopComb.FixedSetClosing.exists_handleMap_of_neg
/-- info: 'TopComb.FixedSetClosing.exists_handleMap_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_handleMap_of_neg

#check TopComb.FixedSetClosing.norm_snd_handleMap_eq
/-- info: 'TopComb.FixedSetClosing.norm_snd_handleMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.norm_snd_handleMap_eq

#check TopComb.FixedSetClosing.norm_snd_handleMap_le
/-- info: 'TopComb.FixedSetClosing.norm_snd_handleMap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.norm_snd_handleMap_le

#check TopComb.FixedSetClosing.neg_fst_le
/-- info: 'TopComb.FixedSetClosing.neg_fst_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.neg_fst_le

#check TopComb.FixedSetClosing.exists_handleMap_of_zero
/-- info: 'TopComb.FixedSetClosing.exists_handleMap_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_handleMap_of_zero

#check TopComb.FixedSetClosing.continuous_gauge
/-- info: 'TopComb.FixedSetClosing.continuous_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.continuous_gauge

#check TopComb.FixedSetClosing.exists_handleMap_of_gauge
/-- info: 'TopComb.FixedSetClosing.exists_handleMap_of_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_handleMap_of_gauge

#check TopComb.FixedSetClosing.gauge_le_of_tendsto
/-- info: 'TopComb.FixedSetClosing.gauge_le_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.gauge_le_of_tendsto

/-! ## `TopComb.FixedSetClosing.HandleAttachment` -/

#check TopComb.FixedSetClosing.flip_apply
/-- info: 'TopComb.FixedSetClosing.flip_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.flip_apply

#check TopComb.FixedSetClosing.side_true
/-- info: 'TopComb.FixedSetClosing.side_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.side_true

#check TopComb.FixedSetClosing.side_false
/-- info: 'TopComb.FixedSetClosing.side_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.side_false

#check TopComb.FixedSetClosing.side_side
/-- info: 'TopComb.FixedSetClosing.side_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.side_side

#check TopComb.FixedSetClosing.side_not
/-- info: 'TopComb.FixedSetClosing.side_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.side_not

#check TopComb.FixedSetClosing.norm_snd_side
/-- info: 'TopComb.FixedSetClosing.norm_snd_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.norm_snd_side

#check TopComb.FixedSetClosing.abs_fst_side
/-- info: 'TopComb.FixedSetClosing.abs_fst_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.abs_fst_side

#check TopComb.FixedSetClosing.fst_handleCoord
/-- info: 'TopComb.FixedSetClosing.fst_handleCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.fst_handleCoord

#check TopComb.FixedSetClosing.snd_handleCoord_ne_zero
/-- info: 'TopComb.FixedSetClosing.snd_handleCoord_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.snd_handleCoord_ne_zero

#check TopComb.FixedSetClosing.snd_handleCoord_not
/-- info: 'TopComb.FixedSetClosing.snd_handleCoord_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.snd_handleCoord_not

#check TopComb.FixedSetClosing.handleCoord_not
/-- info: 'TopComb.FixedSetClosing.handleCoord_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.handleCoord_not

#check TopComb.FixedSetClosing.isOpen_sidePart
/-- info: 'TopComb.FixedSetClosing.isOpen_sidePart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.isOpen_sidePart

#check TopComb.FixedSetClosing.injOn_handleCoord
/-- info: 'TopComb.FixedSetClosing.injOn_handleCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.injOn_handleCoord

#check TopComb.FixedSetClosing.mem_sidePart_of_neg
/-- info: 'TopComb.FixedSetClosing.mem_sidePart_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.mem_sidePart_of_neg

#check TopComb.FixedSetClosing.mem_sidePart_of_pos
/-- info: 'TopComb.FixedSetClosing.mem_sidePart_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.mem_sidePart_of_pos

#check TopComb.FixedSetClosing.isLocalDiffeomorphAt_handleCoord
/-- info: 'TopComb.FixedSetClosing.isLocalDiffeomorphAt_handleCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.isLocalDiffeomorphAt_handleCoord

#check TopComb.FixedSetClosing.exists_side_neg
/-- info: 'TopComb.FixedSetClosing.exists_side_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_side_neg

#check TopComb.FixedSetClosing.side_eq_of_neg
/-- info: 'TopComb.FixedSetClosing.side_eq_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.side_eq_of_neg

#check TopComb.FixedSetClosing.attach_eq
/-- info: 'TopComb.FixedSetClosing.attach_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.attach_eq

#check TopComb.FixedSetClosing.isOpen_sideNeg
/-- info: 'TopComb.FixedSetClosing.isOpen_sideNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.isOpen_sideNeg

#check TopComb.FixedSetClosing.continuousAt_handleCoord
/-- info: 'TopComb.FixedSetClosing.continuousAt_handleCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.continuousAt_handleCoord

#check TopComb.FixedSetClosing.isOpen_overlap
/-- info: 'TopComb.FixedSetClosing.isOpen_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.isOpen_overlap

#check TopComb.FixedSetClosing.IsCylinderPair.isOpenEmbedding
/-- info: 'TopComb.FixedSetClosing.IsCylinderPair.isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderPair.isOpenEmbedding

#check TopComb.FixedSetClosing.IsCylinderPair.mem_footCompl
/-- info: 'TopComb.FixedSetClosing.IsCylinderPair.mem_footCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderPair.mem_footCompl

#check TopComb.FixedSetClosing.IsCylinderPair.isOpen_footCompl
/-- info: 'TopComb.FixedSetClosing.IsCylinderPair.isOpen_footCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderPair.isOpen_footCompl

#check TopComb.FixedSetClosing.IsCylinderPair.mapsTo_attach
/-- info: 'TopComb.FixedSetClosing.IsCylinderPair.mapsTo_attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderPair.mapsTo_attach

#check TopComb.FixedSetClosing.IsCylinderPair.injOn_attach
/-- info: 'TopComb.FixedSetClosing.IsCylinderPair.injOn_attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderPair.injOn_attach

#check TopComb.FixedSetClosing.IsCylinderPair.isLocalDiffeomorphAt_attach_of_neg
/-- info: 'TopComb.FixedSetClosing.IsCylinderPair.isLocalDiffeomorphAt_attach_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderPair.isLocalDiffeomorphAt_attach_of_neg

#check TopComb.FixedSetClosing.IsCylinderPair.mem_overlap_of_mem_closure
/-- info: 'TopComb.FixedSetClosing.IsCylinderPair.mem_overlap_of_mem_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderPair.mem_overlap_of_mem_closure

#check TopComb.FixedSetClosing.IsCylinderPair.exists_isHandleSum
/-- info: 'TopComb.FixedSetClosing.IsCylinderPair.exists_isHandleSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderPair.exists_isHandleSum

/-! ## `TopComb.FixedSetClosing.CylinderEnds` -/

#check TopComb.FixedSetClosing.IsCylinderEnd.isOpenEmbedding
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.isOpenEmbedding

#check TopComb.FixedSetClosing.IsCylinderEnd.height_of_le
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.height_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.height_of_le

#check TopComb.FixedSetClosing.IsCylinderEnd.isClosed_image_cylinder
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.isClosed_image_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.isClosed_image_cylinder

#check TopComb.FixedSetClosing.IsCylinderEnd.isCylinderPair
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.isCylinderPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.isCylinderPair

#check TopComb.FixedSetClosing.continuous_handleHeight
/-- info: 'TopComb.FixedSetClosing.continuous_handleHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.continuous_handleHeight

#check TopComb.FixedSetClosing.snd_ne_zero_of_pos
/-- info: 'TopComb.FixedSetClosing.snd_ne_zero_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.snd_ne_zero_of_pos

#check TopComb.FixedSetClosing.exists_handleCoord_eq
/-- info: 'TopComb.FixedSetClosing.exists_handleCoord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_handleCoord_eq

#check TopComb.FixedSetClosing.eq_of_handleCoord_eq
/-- info: 'TopComb.FixedSetClosing.eq_of_handleCoord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.eq_of_handleCoord_eq

#check TopComb.FixedSetClosing.mem_overlap_of_gauge
/-- info: 'TopComb.FixedSetClosing.mem_overlap_of_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.mem_overlap_of_gauge

#check TopComb.FixedSetClosing.endPoint_handle
/-- info: 'TopComb.FixedSetClosing.endPoint_handle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.endPoint_handle

#check TopComb.FixedSetClosing.endPoint_of_mem
/-- info: 'TopComb.FixedSetClosing.endPoint_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.endPoint_of_mem

#check TopComb.FixedSetClosing.endPoint_cases
/-- info: 'TopComb.FixedSetClosing.endPoint_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.endPoint_cases

#check TopComb.FixedSetClosing.apply_handleCoord
/-- info: 'TopComb.FixedSetClosing.apply_handleCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.apply_handleCoord

#check TopComb.FixedSetClosing.handle_ne_center
/-- info: 'TopComb.FixedSetClosing.handle_ne_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.handle_ne_center

#check TopComb.FixedSetClosing.ne_center
/-- info: 'TopComb.FixedSetClosing.ne_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.ne_center

#check TopComb.FixedSetClosing.endPoint_eq_of_eq
/-- info: 'TopComb.FixedSetClosing.endPoint_eq_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.endPoint_eq_of_eq

#check TopComb.FixedSetClosing.eq_of_endPoint_eq
/-- info: 'TopComb.FixedSetClosing.eq_of_endPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.eq_of_endPoint_eq

#check TopComb.FixedSetClosing.isLocalDiffeomorphAt_endPoint
/-- info: 'TopComb.FixedSetClosing.isLocalDiffeomorphAt_endPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.isLocalDiffeomorphAt_endPoint

#check TopComb.FixedSetClosing.height_attach
/-- info: 'TopComb.FixedSetClosing.height_attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.height_attach

#check TopComb.FixedSetClosing.exists_height
/-- info: 'TopComb.FixedSetClosing.exists_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_height

#check TopComb.FixedSetClosing.isCompact_height
/-- info: 'TopComb.FixedSetClosing.isCompact_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.isCompact_height

#check TopComb.FixedSetClosing.IsCylinderEnd.exists_isCylinderEnd
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.exists_isCylinderEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.exists_isCylinderEnd

/-! ## `TopComb.FixedSetClosing.InteriorEnds` -/

#check TopComb.FixedSetClosing.exists_isCylinderEnd_of_openCollar
/-- info: 'TopComb.FixedSetClosing.exists_isCylinderEnd_of_openCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_isCylinderEnd_of_openCollar

#check TopComb.FixedSetClosing.IsCylinderEnd.comp_diffeomorph
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.comp_diffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.comp_diffeomorph

#check TopComb.FixedSetClosing.exists_interiorEnd
/-- info: 'TopComb.FixedSetClosing.exists_interiorEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_interiorEnd

/-! ## `TopComb.FixedSetClosing.BrieskornPiece` -/

#check TopComb.FixedSetClosing.quadIndex_eq_two_of_cubic
/-- info: 'TopComb.FixedSetClosing.quadIndex_eq_two_of_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.quadIndex_eq_two_of_cubic

#check TopComb.FixedSetClosing.exists_brieskornPiece
/-- info: 'TopComb.FixedSetClosing.exists_brieskornPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_brieskornPiece

/-! ## `TopComb.FixedSetClosing.EndSums` -/

#check TopComb.FixedSetClosing.IsCylinderEnd.sum
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.sum

#check TopComb.FixedSetClosing.isSurgery_of_isSumGluing
/-- info: 'TopComb.FixedSetClosing.isSurgery_of_isSumGluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.isSurgery_of_isSumGluing

#check TopComb.FixedSetClosing.exists_strictMono_neg
/-- info: 'TopComb.FixedSetClosing.exists_strictMono_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_strictMono_neg

#check TopComb.FixedSetClosing.push_apply
/-- info: 'TopComb.FixedSetClosing.push_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.push_apply

#check TopComb.FixedSetClosing.push_of_notMem
/-- info: 'TopComb.FixedSetClosing.push_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.push_of_notMem

#check TopComb.FixedSetClosing.IsCylinderEnd.push_of_height
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.push_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.push_of_height

#check TopComb.FixedSetClosing.IsCylinderEnd.notMem_range
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.notMem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.notMem_range

#check TopComb.FixedSetClosing.IsCylinderEnd.isLocalDiffeomorph_push
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.isLocalDiffeomorph_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.isLocalDiffeomorph_push

#check TopComb.FixedSetClosing.IsCylinderEnd.injective_push
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.injective_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.injective_push

#check TopComb.FixedSetClosing.IsCylinderEnd.continuous_push
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.continuous_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.continuous_push

#check TopComb.FixedSetClosing.IsCylinderEnd.exists_pushing
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.exists_pushing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.exists_pushing

/-! ## `TopComb.FixedSetClosing.ClosedUnion` -/

#check TopComb.FixedSetClosing.IsCylinderEnd.exists_isClosedUnion
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.exists_isClosedUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.exists_isClosedUnion

#check TopComb.FixedSetClosing.IsClosedUnion.isOpenEmbedding₁
/-- info: 'TopComb.FixedSetClosing.IsClosedUnion.isOpenEmbedding₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsClosedUnion.isOpenEmbedding₁

#check TopComb.FixedSetClosing.IsClosedUnion.isOpenEmbedding₂
/-- info: 'TopComb.FixedSetClosing.IsClosedUnion.isOpenEmbedding₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsClosedUnion.isOpenEmbedding₂

#check TopComb.FixedSetClosing.IsClosedUnion.connectedSpace
/-- info: 'TopComb.FixedSetClosing.IsClosedUnion.connectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsClosedUnion.connectedSpace

#check TopComb.FixedSetClosing.IsClosedUnion.subsingleton_pairH
/-- info: 'TopComb.FixedSetClosing.IsClosedUnion.subsingleton_pairH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsClosedUnion.subsingleton_pairH

/-! ## `TopComb.FixedSetClosing.EndVanishing` -/

#check TopComb.FixedSetClosing.IsCylinderEnd.exists_push_out
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.exists_push_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.exists_push_out

#check TopComb.FixedSetClosing.IsCylinderEnd.eq_zero_of_absPull_inclusion
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.eq_zero_of_absPull_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.eq_zero_of_absPull_inclusion

#check TopComb.FixedSetClosing.IsCylinderEnd.subsingleton_pairH
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.subsingleton_pairH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.subsingleton_pairH

/-! ## `TopComb.FixedSetClosing.FixedManifolds` -/

#check TopComb.FixedSetClosing.exists_fixedStructure
/-- info: 'TopComb.FixedSetClosing.exists_fixedStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_fixedStructure

#check TopComb.FixedSetClosing.isLocalDiffeomorphAt_restrict
/-- info: 'TopComb.FixedSetClosing.isLocalDiffeomorphAt_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.isLocalDiffeomorphAt_restrict

#check TopComb.FixedSetClosing.norm_fixedInclusion
/-- info: 'TopComb.FixedSetClosing.norm_fixedInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.norm_fixedInclusion

#check TopComb.FixedSetClosing.fixedInclusionL_apply
/-- info: 'TopComb.FixedSetClosing.fixedInclusionL_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.fixedInclusionL_apply

#check TopComb.FixedSetClosing.injective_fixedInclusion
/-- info: 'TopComb.FixedSetClosing.injective_fixedInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.injective_fixedInclusion

#check TopComb.FixedSetClosing.linInvolution_fixedInclusion
/-- info: 'TopComb.FixedSetClosing.linInvolution_fixedInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.linInvolution_fixedInclusion

#check TopComb.FixedSetClosing.ballParam_fixedInclusion
/-- info: 'TopComb.FixedSetClosing.ballParam_fixedInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.ballParam_fixedInclusion

#check TopComb.FixedSetClosing.exists_fixedStructure_involution
/-- info: 'TopComb.FixedSetClosing.exists_fixedStructure_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_fixedStructure_involution

#check TopComb.FixedSetClosing.isLocalDiffeomorph_of_isPositiveChart
/-- info: 'TopComb.FixedSetClosing.isLocalDiffeomorph_of_isPositiveChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.isLocalDiffeomorph_of_isPositiveChart

#check TopComb.FixedSetClosing.isLocalDiffeomorphAt_of_eq
/-- info: 'TopComb.FixedSetClosing.isLocalDiffeomorphAt_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.isLocalDiffeomorphAt_of_eq

#check TopComb.FixedSetClosing.exists_isSumGluing_fixed
/-- info: 'TopComb.FixedSetClosing.exists_isSumGluing_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_isSumGluing_fixed

/-! ## `TopComb.FixedSetClosing.FixedFillings` -/

#check TopComb.FixedSetClosing.exists_isFixedFrame_of_end
/-- info: 'TopComb.FixedSetClosing.exists_isFixedFrame_of_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_isFixedFrame_of_end

#check TopComb.FixedSetClosing.exists_isCylinderEnd_fixed
/-- info: 'TopComb.FixedSetClosing.exists_isCylinderEnd_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_isCylinderEnd_fixed

/-! ## `TopComb.FixedSetClosing.PieceIndex` -/

#check TopComb.FixedSetClosing.isCompact_compl_empty
/-- info: 'TopComb.FixedSetClosing.isCompact_compl_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.isCompact_compl_empty

#check TopComb.FixedSetClosing.absFunctional_toAbs
/-- info: 'TopComb.FixedSetClosing.absFunctional_toAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.absFunctional_toAbs

#check TopComb.FixedSetClosing.endFunctional_pairPull_of_eq
/-- info: 'TopComb.FixedSetClosing.endFunctional_pairPull_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.endFunctional_pairPull_of_eq

#check TopComb.FixedSetClosing.cupIndex_eq_of_pieces
/-- info: 'TopComb.FixedSetClosing.cupIndex_eq_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.cupIndex_eq_of_pieces

/-! ## `TopComb.FixedSetClosing.OverlapContraction` -/

#check TopComb.FixedSetClosing.continuous_centerSegment
/-- info: 'TopComb.FixedSetClosing.continuous_centerSegment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.continuous_centerSegment

#check TopComb.FixedSetClosing.gauge_centerSegment
/-- info: 'TopComb.FixedSetClosing.gauge_centerSegment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.gauge_centerSegment

#check TopComb.FixedSetClosing.exists_sideInverse
/-- info: 'TopComb.FixedSetClosing.exists_sideInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_sideInverse

#check TopComb.FixedSetClosing.exists_contraction
/-- info: 'TopComb.FixedSetClosing.exists_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_contraction

/-! ## `TopComb.FixedSetClosing.HandleCohomology` -/

#check TopComb.FixedSetClosing.pairPull_connecting_field
/-- info: 'TopComb.FixedSetClosing.pairPull_connecting_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.pairPull_connecting_field

#check TopComb.FixedSetClosing.mem_footCompl_of_neg
/-- info: 'TopComb.FixedSetClosing.mem_footCompl_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.mem_footCompl_of_neg

#check TopComb.FixedSetClosing.mem_footCompl_of_notMem
/-- info: 'TopComb.FixedSetClosing.mem_footCompl_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.mem_footCompl_of_notMem

#check TopComb.FixedSetClosing.mem_footCompl_of_le
/-- info: 'TopComb.FixedSetClosing.mem_footCompl_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.mem_footCompl_of_le

#check TopComb.FixedSetClosing.IsPushing.mem_footCompl
/-- info: 'TopComb.FixedSetClosing.IsPushing.mem_footCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsPushing.mem_footCompl

#check TopComb.FixedSetClosing.IsPushing.mapsTo
/-- info: 'TopComb.FixedSetClosing.IsPushing.mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsPushing.mapsTo

#check TopComb.FixedSetClosing.eq_zero_of_absPull_eq_zero
/-- info: 'TopComb.FixedSetClosing.eq_zero_of_absPull_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.eq_zero_of_absPull_eq_zero

/-! ## `TopComb.FixedSetClosing.HandleFraming` -/

#check TopComb.FixedSetClosing.eventually_gauge_lt
/-- info: 'TopComb.FixedSetClosing.eventually_gauge_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.eventually_gauge_lt

#check TopComb.FixedSetClosing.overlapGauge_eq
/-- info: 'TopComb.FixedSetClosing.overlapGauge_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.overlapGauge_eq

#check TopComb.FixedSetClosing.overlapGauge_pos
/-- info: 'TopComb.FixedSetClosing.overlapGauge_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.overlapGauge_pos

#check TopComb.FixedSetClosing.continuous_overlapGauge
/-- info: 'TopComb.FixedSetClosing.continuous_overlapGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.continuous_overlapGauge

#check TopComb.FixedSetClosing.exists_family_extension
/-- info: 'TopComb.FixedSetClosing.exists_family_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_family_extension

#check TopComb.FixedSetClosing.exists_overlapGauge_eq
/-- info: 'TopComb.FixedSetClosing.exists_overlapGauge_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_overlapGauge_eq

#check TopComb.FixedSetClosing.gauge_eq_overlapGauge
/-- info: 'TopComb.FixedSetClosing.gauge_eq_overlapGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.gauge_eq_overlapGauge

#check TopComb.FixedSetClosing.IsHandleSum.point_cases
/-- info: 'TopComb.FixedSetClosing.IsHandleSum.point_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsHandleSum.point_cases

#check TopComb.FixedSetClosing.IsHandleSum.hasFraming
/-- info: 'TopComb.FixedSetClosing.IsHandleSum.hasFraming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsHandleSum.hasFraming

/-! ## `TopComb.FixedSetClosing.OrientationComparison` -/

#check TopComb.FixedSetClosing.comap_injective
/-- info: 'TopComb.FixedSetClosing.comap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.comap_injective

#check TopComb.FixedSetClosing.comap_eq_of_eqOn
/-- info: 'TopComb.FixedSetClosing.comap_eq_of_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.comap_eq_of_eqOn

#check TopComb.FixedSetClosing.comap_comp_self
/-- info: 'TopComb.FixedSetClosing.comap_comp_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.comap_comp_self

#check TopComb.FixedSetClosing.apply_conj
/-- info: 'TopComb.FixedSetClosing.apply_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.apply_conj

#check TopComb.FixedSetClosing.isOpenEmbedding_conj
/-- info: 'TopComb.FixedSetClosing.isOpenEmbedding_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.isOpenEmbedding_conj

#check TopComb.FixedSetClosing.comap_conj
/-- info: 'TopComb.FixedSetClosing.comap_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.comap_conj

#check TopComb.FixedSetClosing.continuous_quarterTurn
/-- info: 'TopComb.FixedSetClosing.continuous_quarterTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.continuous_quarterTurn

#check TopComb.FixedSetClosing.quarterTurn_quarterTurn
/-- info: 'TopComb.FixedSetClosing.quarterTurn_quarterTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.quarterTurn_quarterTurn

#check TopComb.FixedSetClosing.comap_flip
/-- info: 'TopComb.FixedSetClosing.comap_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.comap_flip

#check TopComb.FixedSetClosing.shrink_shrink
/-- info: 'TopComb.FixedSetClosing.shrink_shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.shrink_shrink

#check TopComb.FixedSetClosing.continuous_shrink
/-- info: 'TopComb.FixedSetClosing.continuous_shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.continuous_shrink

#check TopComb.FixedSetClosing.shrink_one
/-- info: 'TopComb.FixedSetClosing.shrink_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.shrink_one

#check TopComb.FixedSetClosing.continuous_ballParam
/-- info: 'TopComb.FixedSetClosing.continuous_ballParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.continuous_ballParam

#check TopComb.FixedSetClosing.isOpenEmbedding_prodMap_ballParam
/-- info: 'TopComb.FixedSetClosing.isOpenEmbedding_prodMap_ballParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.isOpenEmbedding_prodMap_ballParam

#check TopComb.FixedSetClosing.comap_prodMap_ballParam
/-- info: 'TopComb.FixedSetClosing.comap_prodMap_ballParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.comap_prodMap_ballParam

#check TopComb.FixedSetClosing.exists_line_homeomorph
/-- info: 'TopComb.FixedSetClosing.exists_line_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_line_homeomorph

/-! ## `TopComb.FixedSetClosing.UnionStep` -/

#check TopComb.FixedSetClosing.hasFraming_sum
/-- info: 'TopComb.FixedSetClosing.hasFraming_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.hasFraming_sum

#check TopComb.FixedSetClosing.absH_sum_eq_zero
/-- info: 'TopComb.FixedSetClosing.absH_sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.absH_sum_eq_zero

#check TopComb.FixedSetClosing.IsCylinderEnd.isClosed_image_gauge
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.isClosed_image_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.isClosed_image_gauge

#check TopComb.FixedSetClosing.comap_cylinder_eq
/-- info: 'TopComb.FixedSetClosing.comap_cylinder_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.comap_cylinder_eq

#check TopComb.FixedSetClosing.IsCylinderEnd.isOpenEmbedding_endChart
/-- info: 'TopComb.FixedSetClosing.IsCylinderEnd.isOpenEmbedding_endChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsCylinderEnd.isOpenEmbedding_endChart

#check TopComb.FixedSetClosing.exists_isBandSum
/-- info: 'TopComb.FixedSetClosing.exists_isBandSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_isBandSum

/-! ## `TopComb.FixedSetClosing.IteratedUnion` -/

#check TopComb.FixedSetClosing.IsPieceUnion.isOpenEmbedding
/-- info: 'TopComb.FixedSetClosing.IsPieceUnion.isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsPieceUnion.isOpenEmbedding

#check TopComb.FixedSetClosing.isPieceUnion_self
/-- info: 'TopComb.FixedSetClosing.isPieceUnion_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.isPieceUnion_self

#check TopComb.FixedSetClosing.IsPieceUnion.step
/-- info: 'TopComb.FixedSetClosing.IsPieceUnion.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsPieceUnion.step

#check TopComb.FixedSetClosing.comap_endChart_ballParam
/-- info: 'TopComb.FixedSetClosing.comap_endChart_ballParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.comap_endChart_ballParam

/-! ## `TopComb.FixedSetClosing.RepeatedSums` -/

#check TopComb.FixedSetClosing.exists_isPieceUnion_fixed
/-- info: 'TopComb.FixedSetClosing.exists_isPieceUnion_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_isPieceUnion_fixed

/-! ## `TopComb.FixedSetClosing.ClosedSum` -/

#check TopComb.FixedSetClosing.eq_zero_of_absPull_isOpenEmbedding
/-- info: 'TopComb.FixedSetClosing.eq_zero_of_absPull_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.eq_zero_of_absPull_isOpenEmbedding

#check TopComb.FixedSetClosing.nonempty_homologicalOrientation_of_absH
/-- info: 'TopComb.FixedSetClosing.nonempty_homologicalOrientation_of_absH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.nonempty_homologicalOrientation_of_absH

#check TopComb.FixedSetClosing.IsPieceUnion.exists_comap_eq
/-- info: 'TopComb.FixedSetClosing.IsPieceUnion.exists_comap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsPieceUnion.exists_comap_eq

#check TopComb.FixedSetClosing.exists_closedSum
/-- info: 'TopComb.FixedSetClosing.exists_closedSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_closedSum

/-! ## `TopComb.FixedSetClosing.FixedBrieskorn` -/

#check TopComb.FixedSetClosing.extendL_apply
/-- info: 'TopComb.FixedSetClosing.extendL_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.extendL_apply

#check TopComb.FixedSetClosing.extendL_apply_of_notMem
/-- info: 'TopComb.FixedSetClosing.extendL_apply_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.extendL_apply_of_notMem

#check TopComb.FixedSetClosing.extendL_apply_of_mem
/-- info: 'TopComb.FixedSetClosing.extendL_apply_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.extendL_apply_of_mem

#check TopComb.FixedSetClosing.injective_extendL
/-- info: 'TopComb.FixedSetClosing.injective_extendL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.injective_extendL

#check TopComb.FixedSetClosing.sum_extend
/-- info: 'TopComb.FixedSetClosing.sum_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.sum_extend

#check TopComb.FixedSetClosing.contMDiff_extendPoint
/-- info: 'TopComb.FixedSetClosing.contMDiff_extendPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.contMDiff_extendPoint

#check TopComb.FixedSetClosing.injective_mfderiv_extendPoint
/-- info: 'TopComb.FixedSetClosing.injective_mfderiv_extendPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.injective_mfderiv_extendPoint

#check TopComb.FixedSetClosing.exists_fixedBrieskorn
/-- info: 'TopComb.FixedSetClosing.exists_fixedBrieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_fixedBrieskorn

/-! ## `TopComb.FixedSetClosing.Main` -/

#check TopComb.FixedSetClosing.IsClosing.injective_mod
/-- info: 'TopComb.FixedSetClosing.IsClosing.injective_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsClosing.injective_mod

#check TopComb.FixedSetClosing.IsClosing.injective_real
/-- info: 'TopComb.FixedSetClosing.IsClosing.injective_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.IsClosing.injective_real

#check TopComb.FixedSetClosing.exists_closing
/-- info: 'TopComb.FixedSetClosing.exists_closing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSetClosing.exists_closing
