module

import TopComb.SpectralSequence.CellHomology
import TopComb.SpectralSequence.CellRanks
import TopComb.SpectralSequence.Cells
import TopComb.SpectralSequence.Convergence
import TopComb.SpectralSequence.Embedding
import TopComb.SpectralSequence.EmbeddingNaturality
import TopComb.SpectralSequence.Filtered
import TopComb.SpectralSequence.FilteredRanks
import TopComb.SpectralSequence.Homological
import TopComb.SpectralSequence.Naturality
import TopComb.SpectralSequence.NerveCells
import TopComb.SpectralSequence.Pages
import TopComb.SpectralSequence.Prepend
import TopComb.SpectralSequence.Ranks
import TopComb.SpectralSequence.Tableau

/-! # Axiom audit of the spectral sequences of filtrations, their ranks and cell filtrations -/

#check TopComb.CochainFiltration
/--
info: 'TopComb.CochainFiltration' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration

#check TopComb.CochainFiltration.IsFiniteBetween
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween

#check TopComb.CochainFiltration.IsFiniteBetween.eq_top
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.eq_top' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.eq_top

#check TopComb.CochainFiltration.IsFiniteBetween.eq_bot
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.eq_bot

#check TopComb.CochainFiltration.IsFiniteBetween.mono
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.mono

#check TopComb.CochainFiltration.d_comp_d_apply
/--
info: 'TopComb.CochainFiltration.d_comp_d_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.d_comp_d_apply

#check TopComb.CochainFiltration.piece
/--
info: 'TopComb.CochainFiltration.piece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.piece

#check TopComb.CochainFiltration.incl
/--
info: 'TopComb.CochainFiltration.incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.incl

#check TopComb.CochainFiltration.incl_apply
/--
info: 'TopComb.CochainFiltration.incl_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.incl_apply

#check TopComb.CochainFiltration.pieceLE
/--
info: 'TopComb.CochainFiltration.pieceLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.pieceLE

#check TopComb.CochainFiltration.pieceLE_incl
/--
info: 'TopComb.CochainFiltration.pieceLE_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.pieceLE_incl

#check TopComb.CochainFiltration.subobject
/--
info: 'TopComb.CochainFiltration.subobject' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.subobject

#check TopComb.CochainFiltration.subobjectSubmodule_subobject
/--
info: 'TopComb.CochainFiltration.subobjectSubmodule_subobject' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.subobjectSubmodule_subobject

#check TopComb.CochainFiltration.antitone_subobject
/--
info: 'TopComb.CochainFiltration.antitone_subobject' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.antitone_subobject

#check TopComb.CochainFiltration.subobject_eq_top
/--
info: 'TopComb.CochainFiltration.subobject_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.subobject_eq_top

#check TopComb.CochainFiltration.subobject_eq_bot
/--
info: 'TopComb.CochainFiltration.subobject_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.subobject_eq_bot

#check TopComb.CochainFiltration.spectralSequenceOne
/--
info: 'TopComb.CochainFiltration.spectralSequenceOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.spectralSequenceOne

#check TopComb.CochainFiltration.ofSubobjects
/--
info: 'TopComb.CochainFiltration.ofSubobjects' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.ofSubobjects

#check TopComb.CochainFiltration.subobject_ofSubobjects
/--
info: 'TopComb.CochainFiltration.subobject_ofSubobjects' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.subobject_ofSubobjects

#check TopComb.CochainFiltration.comap
/--
info: 'TopComb.CochainFiltration.comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.comap

#check TopComb.CochainFiltration.extendEquiv
/--
info: 'TopComb.CochainFiltration.extendEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.extendEquiv

#check TopComb.CochainFiltration.d_extendEquiv
/--
info: 'TopComb.CochainFiltration.d_extendEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.d_extendEquiv

#check TopComb.CochainFiltration.ofEmbedding
/--
info: 'TopComb.CochainFiltration.ofEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.ofEmbedding

#check TopComb.CochainFiltration.extendEquiv_mem_ofEmbedding
/--
info: 'TopComb.CochainFiltration.extendEquiv_mem_ofEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.extendEquiv_mem_ofEmbedding

#check TopComb.CochainFiltration.isFiniteBetween_ofEmbedding
/--
info: 'TopComb.CochainFiltration.isFiniteBetween_ofEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.isFiniteBetween_ofEmbedding

#check TopComb.CochainFiltration.finite_extend_X
/--
info: 'TopComb.CochainFiltration.finite_extend_X' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.finite_extend_X

#check TopComb.CochainFiltration.ofNat
/--
info: 'TopComb.CochainFiltration.ofNat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.ofNat

#check TopComb.CochainFiltration.ofChainNat
/--
info: 'TopComb.CochainFiltration.ofChainNat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.ofChainNat

#check TopComb.SpectralSequence.le_of_le_of_add_one_eq
/--
info: 'TopComb.SpectralSequence.le_of_le_of_add_one_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.le_of_le_of_add_one_eq

#check TopComb.SpectralSequence.le_of_le_of_add_one_eq'
/--
info: 'TopComb.SpectralSequence.le_of_le_of_add_one_eq'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.le_of_le_of_add_one_eq'

#check TopComb.SpectralSequence.le_of_le_of_ne
/--
info: 'TopComb.SpectralSequence.le_of_le_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.le_of_le_of_ne

#check TopComb.SpectralSequence.prependPage
/--
info: 'TopComb.SpectralSequence.prependPage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prependPage

#check TopComb.SpectralSequence.prependPage_self
/--
info: 'TopComb.SpectralSequence.prependPage_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prependPage_self

#check TopComb.SpectralSequence.prependPage_of_le
/--
info: 'TopComb.SpectralSequence.prependPage_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prependPage_of_le

#check TopComb.SpectralSequence.prependIso
/--
info: 'TopComb.SpectralSequence.prependIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prependIso

#check TopComb.SpectralSequence.prepend
/--
info: 'TopComb.SpectralSequence.prepend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prepend

#check TopComb.SpectralSequence.prepend_page_self
/--
info: 'TopComb.SpectralSequence.prepend_page_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prepend_page_self

#check TopComb.SpectralSequence.prepend_page_of_le
/--
info: 'TopComb.SpectralSequence.prepend_page_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prepend_page_of_le

#check TopComb.SpectralSequence.prependPageSelfIso
/--
info: 'TopComb.SpectralSequence.prependPageSelfIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prependPageSelfIso

#check TopComb.SpectralSequence.prependPageIso
/--
info: 'TopComb.SpectralSequence.prependPageIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prependPageIso

#check TopComb.SpectralSequence.prepend_iso_self
/--
info: 'TopComb.SpectralSequence.prepend_iso_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prepend_iso_self

#check TopComb.SpectralSequence.prepend_iso_of_le
/--
info: 'TopComb.SpectralSequence.prepend_iso_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prepend_iso_of_le

#check TopComb.SpectralSequence.prependPageMap
/--
info: 'TopComb.SpectralSequence.prependPageMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prependPageMap

#check TopComb.SpectralSequence.prependPageMap_self
/--
info: 'TopComb.SpectralSequence.prependPageMap_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prependPageMap_self

#check TopComb.SpectralSequence.prependPageMap_of_le
/--
info: 'TopComb.SpectralSequence.prependPageMap_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prependPageMap_of_le

#check TopComb.SpectralSequence.prependMap
/--
info: 'TopComb.SpectralSequence.prependMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prependMap

#check TopComb.SpectralSequence.prependMap_hom_self
/--
info: 'TopComb.SpectralSequence.prependMap_hom_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prependMap_hom_self

#check TopComb.SpectralSequence.prependMap_hom_of_le
/--
info: 'TopComb.SpectralSequence.prependMap_hom_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prependMap_hom_of_le

#check TopComb.SpectralSequence.prependMap_hom_self_comp
/--
info: 'TopComb.SpectralSequence.prependMap_hom_self_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prependMap_hom_self_comp

#check TopComb.SpectralSequence.prependMap_hom_of_le_comp
/--
info: 'TopComb.SpectralSequence.prependMap_hom_of_le_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.prependMap_hom_of_le_comp

#check TopComb.CochainFiltration.Z
/--
info: 'TopComb.CochainFiltration.Z' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.Z

#check TopComb.CochainFiltration.B
/--
info: 'TopComb.CochainFiltration.B' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.B

#check TopComb.CochainFiltration.ZInf
/--
info: 'TopComb.CochainFiltration.ZInf' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.ZInf

#check TopComb.CochainFiltration.BInf
/--
info: 'TopComb.CochainFiltration.BInf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.BInf

#check TopComb.CochainFiltration.mem_Z
/--
info: 'TopComb.CochainFiltration.mem_Z' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.mem_Z

#check TopComb.CochainFiltration.mem_B
/--
info: 'TopComb.CochainFiltration.mem_B' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.mem_B

#check TopComb.CochainFiltration.mem_ZInf
/--
info: 'TopComb.CochainFiltration.mem_ZInf' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.mem_ZInf

#check TopComb.CochainFiltration.mem_BInf
/--
info: 'TopComb.CochainFiltration.mem_BInf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.mem_BInf

#check TopComb.CochainFiltration.Z_le_sub
/--
info: 'TopComb.CochainFiltration.Z_le_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.Z_le_sub

#check TopComb.CochainFiltration.Z_anti
/--
info: 'TopComb.CochainFiltration.Z_anti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.Z_anti

#check TopComb.CochainFiltration.B_mono
/--
info: 'TopComb.CochainFiltration.B_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.B_mono

#check TopComb.CochainFiltration.B_le_BInf
/--
info: 'TopComb.CochainFiltration.B_le_BInf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.B_le_BInf

#check TopComb.CochainFiltration.BInf_le_ZInf
/--
info: 'TopComb.CochainFiltration.BInf_le_ZInf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.BInf_le_ZInf

#check TopComb.CochainFiltration.ZInf_le_Z
/--
info: 'TopComb.CochainFiltration.ZInf_le_Z' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.ZInf_le_Z

#check TopComb.CochainFiltration.Z_of_nonpos
/--
info: 'TopComb.CochainFiltration.Z_of_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.Z_of_nonpos

#check TopComb.CochainFiltration.B_of_nonpos
/--
info: 'TopComb.CochainFiltration.B_of_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.B_of_nonpos

#check TopComb.CochainFiltration.d_mem_Z
/--
info: 'TopComb.CochainFiltration.d_mem_Z' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.d_mem_Z

#check TopComb.CochainFiltration.W
/--
info: 'TopComb.CochainFiltration.W' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.W

#check TopComb.CochainFiltration.W_le_Z
/--
info: 'TopComb.CochainFiltration.W_le_Z' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.W_le_Z

#check TopComb.CochainFiltration.mem_W_iff
/--
info: 'TopComb.CochainFiltration.mem_W_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.mem_W_iff

#check TopComb.CochainFiltration.d_mem_W
/--
info: 'TopComb.CochainFiltration.d_mem_W' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.d_mem_W

#check TopComb.CochainFiltration.Entry
/--
info: 'TopComb.CochainFiltration.Entry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.Entry

#check TopComb.CochainFiltration.EntryInf
/--
info: 'TopComb.CochainFiltration.EntryInf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.EntryInf

#check TopComb.CochainFiltration.zD
/--
info: 'TopComb.CochainFiltration.zD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.zD

#check TopComb.CochainFiltration.entryD
/--
info: 'TopComb.CochainFiltration.entryD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.entryD

#check TopComb.CochainFiltration.entryD_mk
/--
info: 'TopComb.CochainFiltration.entryD_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.entryD_mk

#check TopComb.CochainFiltration.entryD_entryD
/--
info: 'TopComb.CochainFiltration.entryD_entryD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.entryD_entryD

#check TopComb.CochainFiltration.Gr
/--
info: 'TopComb.CochainFiltration.Gr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.Gr

#check TopComb.CochainFiltration.gr_mk_eq_zero_iff
/--
info: 'TopComb.CochainFiltration.gr_mk_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.gr_mk_eq_zero_iff

#check TopComb.CochainFiltration.grD
/--
info: 'TopComb.CochainFiltration.grD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.grD

#check TopComb.CochainFiltration.grD_mk
/--
info: 'TopComb.CochainFiltration.grD_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.grD_mk

#check TopComb.CochainFiltration.grComplex
/--
info: 'TopComb.CochainFiltration.grComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.grComplex

#check TopComb.CochainFiltration.grπ
/--
info: 'TopComb.CochainFiltration.grπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.grπ

#check TopComb.CochainFiltration.zeroPage
/--
info: 'TopComb.CochainFiltration.zeroPage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.zeroPage

#check TopComb.CochainFiltration.zeroPage_d_mk
/--
info: 'TopComb.CochainFiltration.zeroPage_d_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.zeroPage_d_mk

#check TopComb.CochainFiltration.RepresentsOne
/--
info: 'TopComb.CochainFiltration.RepresentsOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.RepresentsOne

#check TopComb.CochainFiltration.RepresentsOne.unique
/--
info: 'TopComb.CochainFiltration.RepresentsOne.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.RepresentsOne.unique

#check TopComb.CochainFiltration.RepresentsOne.add
/--
info: 'TopComb.CochainFiltration.RepresentsOne.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.RepresentsOne.add

#check TopComb.CochainFiltration.RepresentsOne.smul
/--
info: 'TopComb.CochainFiltration.RepresentsOne.smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.RepresentsOne.smul

#check TopComb.CochainFiltration.exists_representsOne
/--
info: 'TopComb.CochainFiltration.exists_representsOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.exists_representsOne

#check TopComb.CochainFiltration.pageClassOne
/--
info: 'TopComb.CochainFiltration.pageClassOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.pageClassOne

#check TopComb.CochainFiltration.representsOne_pageClassOne
/--
info: 'TopComb.CochainFiltration.representsOne_pageClassOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.representsOne_pageClassOne

#check TopComb.CochainFiltration.RepresentsOne.pageClassOne_eq
/--
info: 'TopComb.CochainFiltration.RepresentsOne.pageClassOne_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.RepresentsOne.pageClassOne_eq

#check TopComb.CochainFiltration.surjective_pageClassOne
/--
info: 'TopComb.CochainFiltration.surjective_pageClassOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.surjective_pageClassOne

#check TopComb.CochainFiltration.pageClassOne_eq_zero_iff
/--
info: 'TopComb.CochainFiltration.pageClassOne_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.pageClassOne_eq_zero_iff

#check TopComb.CochainFiltration.page_d_pageClassOne
/--
info: 'TopComb.CochainFiltration.page_d_pageClassOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.page_d_pageClassOne

#check TopComb.CochainFiltration.zeroPageClass
/--
info: 'TopComb.CochainFiltration.zeroPageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.zeroPageClass

#check TopComb.CochainFiltration.surjective_zeroPageClass
/--
info: 'TopComb.CochainFiltration.surjective_zeroPageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.surjective_zeroPageClass

#check TopComb.CochainFiltration.zeroPageClass_eq_zero_iff
/--
info: 'TopComb.CochainFiltration.zeroPageClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.zeroPageClass_eq_zero_iff

#check TopComb.CochainFiltration.exists_zeroPageHomologyEquiv
/--
info: 'TopComb.CochainFiltration.exists_zeroPageHomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.exists_zeroPageHomologyEquiv

#check TopComb.CochainFiltration.zeroPageHomologyIso
/--
info: 'TopComb.CochainFiltration.zeroPageHomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.zeroPageHomologyIso

#check TopComb.CochainFiltration.zeroPageHomologyIso_hom_apply
/--
info: 'TopComb.CochainFiltration.zeroPageHomologyIso_hom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.zeroPageHomologyIso_hom_apply

#check TopComb.CochainFiltration.spectralSequence
/--
info: 'TopComb.CochainFiltration.spectralSequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.spectralSequence

#check TopComb.CochainFiltration.page_zero
/--
info: 'TopComb.CochainFiltration.page_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.page_zero

#check TopComb.CochainFiltration.page_of_one_le
/--
info: 'TopComb.CochainFiltration.page_of_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.page_of_one_le

#check TopComb.CochainFiltration.zeroEntry
/--
info: 'TopComb.CochainFiltration.zeroEntry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.zeroEntry

#check TopComb.CochainFiltration.pageClass
/--
info: 'TopComb.CochainFiltration.pageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.pageClass

#check TopComb.CochainFiltration.pageZeroIso
/--
info: 'TopComb.CochainFiltration.pageZeroIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.pageZeroIso

#check TopComb.CochainFiltration.pageIsoOne
/--
info: 'TopComb.CochainFiltration.pageIsoOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.pageIsoOne

#check TopComb.CochainFiltration.pageZeroIso_hom_pageClass
/--
info: 'TopComb.CochainFiltration.pageZeroIso_hom_pageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.pageZeroIso_hom_pageClass

#check TopComb.CochainFiltration.pageIsoOne_hom_pageClass
/--
info: 'TopComb.CochainFiltration.pageIsoOne_hom_pageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.pageIsoOne_hom_pageClass

#check TopComb.CochainFiltration.injective_pageZeroIso
/--
info: 'TopComb.CochainFiltration.injective_pageZeroIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.injective_pageZeroIso

#check TopComb.CochainFiltration.injective_pageIsoOne
/--
info: 'TopComb.CochainFiltration.injective_pageIsoOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.injective_pageIsoOne

#check TopComb.CochainFiltration.surjective_pageClass
/--
info: 'TopComb.CochainFiltration.surjective_pageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.surjective_pageClass

#check TopComb.CochainFiltration.pageClass_eq_zero_iff
/--
info: 'TopComb.CochainFiltration.pageClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.pageClass_eq_zero_iff

#check TopComb.CochainFiltration.pageClass_eq_iff
/--
info: 'TopComb.CochainFiltration.pageClass_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.pageClass_eq_iff

#check TopComb.CochainFiltration.page_d_pageClass
/--
info: 'TopComb.CochainFiltration.page_d_pageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.page_d_pageClass

#check TopComb.CochainFiltration.pageEquiv
/--
info: 'TopComb.CochainFiltration.pageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.pageEquiv

#check TopComb.CochainFiltration.pageEquiv_mk
/--
info: 'TopComb.CochainFiltration.pageEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.pageEquiv_mk

#check TopComb.CochainFiltration.page_d_pageEquiv
/--
info: 'TopComb.CochainFiltration.page_d_pageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.page_d_pageEquiv

#check TopComb.CochainFiltration.d_comp_inclusion_eq_zero
/--
info: 'TopComb.CochainFiltration.d_comp_inclusion_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.d_comp_inclusion_eq_zero

#check TopComb.CochainFiltration.exists_firstPageEquiv
/--
info: 'TopComb.CochainFiltration.exists_firstPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.exists_firstPageEquiv

#check TopComb.CochainFiltration.firstPageEquivOfSurjective
/--
info: 'TopComb.CochainFiltration.firstPageEquivOfSurjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.firstPageEquivOfSurjective

#check TopComb.CochainFiltration.firstPageEquivOfSurjective_pageClass
/--
info: 'TopComb.CochainFiltration.firstPageEquivOfSurjective_pageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.firstPageEquivOfSurjective_pageClass

#check TopComb.CochainFiltration.firstPageEquiv
/--
info: 'TopComb.CochainFiltration.firstPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.firstPageEquiv

#check TopComb.CochainFiltration.zerothPageEquiv
/--
info: 'TopComb.CochainFiltration.zerothPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.zerothPageEquiv

#check TopComb.CochainFiltration.zerothPageEquiv_mk
/--
info: 'TopComb.CochainFiltration.zerothPageEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.zerothPageEquiv_mk

#check TopComb.CochainFiltration.subsingleton_page
/--
info: 'TopComb.CochainFiltration.subsingleton_page' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.subsingleton_page

#check TopComb.CochainFiltration.IsFiniteBetween.subsingleton_page
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.subsingleton_page' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.subsingleton_page

#check TopComb.CochainFiltration.IsFiniteBetween.page_d_eq_zero
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.page_d_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.page_d_eq_zero

#check TopComb.CochainFiltration.homologySub
/--
info: 'TopComb.CochainFiltration.homologySub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.homologySub

#check TopComb.CochainFiltration.cocycleClass
/--
info: 'TopComb.CochainFiltration.cocycleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.cocycleClass

#check TopComb.CochainFiltration.cocycleClass_eq_iff
/--
info: 'TopComb.CochainFiltration.cocycleClass_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.cocycleClass_eq_iff

#check TopComb.CochainFiltration.cocycleClass_eq_zero_iff
/--
info: 'TopComb.CochainFiltration.cocycleClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.cocycleClass_eq_zero_iff

#check TopComb.CochainFiltration.range_cocycleClass
/--
info: 'TopComb.CochainFiltration.range_cocycleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.range_cocycleClass

#check TopComb.CochainFiltration.mem_homologySub_iff
/--
info: 'TopComb.CochainFiltration.mem_homologySub_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.mem_homologySub_iff

#check TopComb.CochainFiltration.cocycleClass_mem
/--
info: 'TopComb.CochainFiltration.cocycleClass_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.cocycleClass_mem

#check TopComb.CochainFiltration.homologySub_anti
/--
info: 'TopComb.CochainFiltration.homologySub_anti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.homologySub_anti

#check TopComb.CochainFiltration.IsFiniteBetween.homologySub_eq_top
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.homologySub_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.homologySub_eq_top

#check TopComb.CochainFiltration.IsFiniteBetween.homologySub_eq_bot
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.homologySub_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.homologySub_eq_bot

#check TopComb.CochainFiltration.IsFiniteBetween.Z_eq_ZInf
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.Z_eq_ZInf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.Z_eq_ZInf

#check TopComb.CochainFiltration.IsFiniteBetween.B_eq_BInf
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.B_eq_BInf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.B_eq_BInf

#check TopComb.CochainFiltration.IsFiniteBetween.W_eq
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.W_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.W_eq

#check TopComb.CochainFiltration.IsFiniteBetween.exists_entryInfEquiv
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.exists_entryInfEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.exists_entryInfEquiv

#check TopComb.CochainFiltration.IsFiniteBetween.entryInfEquiv
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.entryInfEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.entryInfEquiv

#check TopComb.CochainFiltration.IsFiniteBetween.entryInfEquiv_mk
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.entryInfEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.entryInfEquiv_mk

#check TopComb.CochainFiltration.exists_entryInfGradedEquiv
/--
info: 'TopComb.CochainFiltration.exists_entryInfGradedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.exists_entryInfGradedEquiv

#check TopComb.CochainFiltration.IsFiniteBetween.gradedEquiv
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.gradedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.gradedEquiv

#check TopComb.CochainFiltration.IsFiniteBetween.gradedEquiv_pageClass
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.gradedEquiv_pageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.gradedEquiv_pageClass

#check TopComb.CochainFiltration.IsFiniteBetween.pageClass_eq_zero_iff_cocycleClass_mem
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.pageClass_eq_zero_iff_cocycleClass_mem'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.pageClass_eq_zero_iff_cocycleClass_mem

#check TopComb.CochainFiltration.initLastLinearEquiv
/--
info: 'TopComb.CochainFiltration.initLastLinearEquiv' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.initLastLinearEquiv

#check TopComb.CochainFiltration.exists_equiv_pi_quotient
/--
info: 'TopComb.CochainFiltration.exists_equiv_pi_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.exists_equiv_pi_quotient

#check TopComb.CochainFiltration.IsFiniteBetween.exists_homology_equiv_pi
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.exists_homology_equiv_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.exists_homology_equiv_pi

#check TopComb.CochainFiltration.IsMap
/--
info: 'TopComb.CochainFiltration.IsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsMap

#check TopComb.CochainFiltration.IsMap.id
/--
info: 'TopComb.CochainFiltration.IsMap.id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsMap.id

#check TopComb.CochainFiltration.IsMap.comp
/--
info: 'TopComb.CochainFiltration.IsMap.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsMap.comp

#check TopComb.CochainFiltration.f_d_apply
/--
info: 'TopComb.CochainFiltration.f_d_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.f_d_apply

#check TopComb.CochainFiltration.pieceMap
/--
info: 'TopComb.CochainFiltration.pieceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.pieceMap

#check TopComb.CochainFiltration.IsMap.factors
/--
info: 'TopComb.CochainFiltration.IsMap.factors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsMap.factors

#check TopComb.CochainFiltration.IsMap.map_mem_Z
/--
info: 'TopComb.CochainFiltration.IsMap.map_mem_Z' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsMap.map_mem_Z

#check TopComb.CochainFiltration.IsMap.map_mem_ZInf
/--
info: 'TopComb.CochainFiltration.IsMap.map_mem_ZInf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsMap.map_mem_ZInf

#check TopComb.CochainFiltration.zMap
/--
info: 'TopComb.CochainFiltration.zMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.zMap

#check TopComb.CochainFiltration.spectralSequenceOneMap
/--
info: 'TopComb.CochainFiltration.spectralSequenceOneMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.spectralSequenceOneMap

#check TopComb.CochainFiltration.spectralSequenceOneMap_pageClassOne
/--
info: 'TopComb.CochainFiltration.spectralSequenceOneMap_pageClassOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.spectralSequenceOneMap_pageClassOne

#check TopComb.CochainFiltration.grMap
/--
info: 'TopComb.CochainFiltration.grMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.grMap

#check TopComb.CochainFiltration.zeroPageMap
/--
info: 'TopComb.CochainFiltration.zeroPageMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.zeroPageMap

#check TopComb.CochainFiltration.homologyMap_zeroPageMap
/--
info: 'TopComb.CochainFiltration.homologyMap_zeroPageMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.homologyMap_zeroPageMap

#check TopComb.CochainFiltration.spectralSequenceMap
/--
info: 'TopComb.CochainFiltration.spectralSequenceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.spectralSequenceMap

#check TopComb.CochainFiltration.spectralSequenceMap_pageClass
/--
info: 'TopComb.CochainFiltration.spectralSequenceMap_pageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.spectralSequenceMap_pageClass

#check TopComb.CochainFiltration.hom_ext
/--
info: 'TopComb.CochainFiltration.hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.hom_ext

#check TopComb.CochainFiltration.spectralSequenceMap_id
/--
info: 'TopComb.CochainFiltration.spectralSequenceMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.spectralSequenceMap_id

#check TopComb.CochainFiltration.spectralSequenceMap_comp
/--
info: 'TopComb.CochainFiltration.spectralSequenceMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.spectralSequenceMap_comp

#check TopComb.CochainFiltration.bijective_hom_f_of_le
/--
info: 'TopComb.CochainFiltration.bijective_hom_f_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.bijective_hom_f_of_le

#check TopComb.CochainFiltration.homologyMap_cocycleClass
/--
info: 'TopComb.CochainFiltration.homologyMap_cocycleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.homologyMap_cocycleClass

#check TopComb.CochainFiltration.IsMap.bijective_homologyMap
/--
info: 'TopComb.CochainFiltration.IsMap.bijective_homologyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsMap.bijective_homologyMap

#check TopComb.SpectralSequence.subsingleton_homology
/--
info: 'TopComb.SpectralSequence.subsingleton_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.subsingleton_homology

#check TopComb.SpectralSequence.finrank_range_add_finrank_ker
/--
info: 'TopComb.SpectralSequence.finrank_range_add_finrank_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.finrank_range_add_finrank_ker

#check TopComb.SpectralSequence.finrank_X_eq
/--
info: 'TopComb.SpectralSequence.finrank_X_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.finrank_X_eq

#check TopComb.SpectralSequence.diagonalRank
/--
info: 'TopComb.SpectralSequence.diagonalRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.diagonalRank

#check TopComb.SpectralSequence.diagonalRank_congr
/--
info: 'TopComb.SpectralSequence.diagonalRank_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.diagonalRank_congr

#check TopComb.SpectralSequence.support_finrank_subset
/--
info: 'TopComb.SpectralSequence.support_finrank_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.support_finrank_subset

#check TopComb.SpectralSequence.diagonalRank_eq_sum
/--
info: 'TopComb.SpectralSequence.diagonalRank_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.diagonalRank_eq_sum

#check TopComb.SpectralSequence.exists_diagonalRank_eq_homology
/--
info: 'TopComb.SpectralSequence.exists_diagonalRank_eq_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.exists_diagonalRank_eq_homology

#check TopComb.SpectralSequence.subsingleton_page_of_le
/--
info: 'TopComb.SpectralSequence.subsingleton_page_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.subsingleton_page_of_le

#check TopComb.SpectralSequence.finite_homology
/--
info: 'TopComb.SpectralSequence.finite_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.finite_homology

#check TopComb.SpectralSequence.finite_page_of_le
/--
info: 'TopComb.SpectralSequence.finite_page_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.finite_page_of_le

#check TopComb.SpectralSequence.finrank_page_le
/--
info: 'TopComb.SpectralSequence.finrank_page_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.finrank_page_le

#check TopComb.SpectralSequence.exists_diagonalRank_page_eq
/--
info: 'TopComb.SpectralSequence.exists_diagonalRank_page_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.exists_diagonalRank_page_eq

#check TopComb.SpectralSequence.Convergence
/--
info: 'TopComb.SpectralSequence.Convergence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.Convergence

#check TopComb.SpectralSequence.Convergence.fil_natCast_eq_bot
/--
info: 'TopComb.SpectralSequence.Convergence.fil_natCast_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.Convergence.fil_natCast_eq_bot

#check TopComb.SpectralSequence.Convergence.subsingleton
/--
info: 'TopComb.SpectralSequence.Convergence.subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.Convergence.subsingleton

#check TopComb.SpectralSequence.Convergence.nonempty_equiv_of_subsingleton
/--
info: 'TopComb.SpectralSequence.Convergence.nonempty_equiv_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.Convergence.nonempty_equiv_of_subsingleton

#check TopComb.SpectralSequence.Convergence.finite_and_finrank_fil
/--
info: 'TopComb.SpectralSequence.Convergence.finite_and_finrank_fil' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.Convergence.finite_and_finrank_fil

#check TopComb.SpectralSequence.Convergence.finite
/--
info: 'TopComb.SpectralSequence.Convergence.finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.Convergence.finite

#check TopComb.SpectralSequence.Convergence.finrank_eq_diagonalRank
/--
info: 'TopComb.SpectralSequence.Convergence.finrank_eq_diagonalRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.Convergence.finrank_eq_diagonalRank

#check TopComb.SpectralSequence.Convergence.exists_diagonalRank_eq
/--
info: 'TopComb.SpectralSequence.Convergence.exists_diagonalRank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.Convergence.exists_diagonalRank_eq

#check TopComb.SpectralSequence.Convergence.finrank_le
/--
info: 'TopComb.SpectralSequence.Convergence.finrank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.Convergence.finrank_le

#check TopComb.SpectralSequence.Convergence.le_finrank_sub
/--
info: 'TopComb.SpectralSequence.Convergence.le_finrank_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.Convergence.le_finrank_sub

#check TopComb.SpectralSequence.bigradedEulerChar
/--
info: 'TopComb.SpectralSequence.bigradedEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.bigradedEulerChar

#check TopComb.SpectralSequence.eulerCharSigns
/--
info: 'TopComb.SpectralSequence.eulerCharSigns' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.eulerCharSigns

#check TopComb.SpectralSequence.eulerChar_eq_bigradedEulerChar
/--
info: 'TopComb.SpectralSequence.eulerChar_eq_bigradedEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.eulerChar_eq_bigradedEulerChar

#check TopComb.SpectralSequence.finite_support_diagonal
/--
info: 'TopComb.SpectralSequence.finite_support_diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.finite_support_diagonal

#check TopComb.SpectralSequence.finite_support_diagonalRank
/--
info: 'TopComb.SpectralSequence.finite_support_diagonalRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.finite_support_diagonalRank

#check TopComb.SpectralSequence.bigradedEulerChar_eq_finsum_diagonalRank
/--
info: 'TopComb.SpectralSequence.bigradedEulerChar_eq_finsum_diagonalRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.bigradedEulerChar_eq_finsum_diagonalRank

#check TopComb.SpectralSequence.finsum_negOnePow_eq
/--
info: 'TopComb.SpectralSequence.finsum_negOnePow_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.finsum_negOnePow_eq

#check TopComb.SpectralSequence.Convergence.bigradedEulerChar_eq
/--
info: 'TopComb.SpectralSequence.Convergence.bigradedEulerChar_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectralSequence.Convergence.bigradedEulerChar_eq

#check TopComb.CochainFiltration.IsFiniteBetween.subsingleton_graded
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.subsingleton_graded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.subsingleton_graded

#check TopComb.CochainFiltration.IsFiniteBetween.nonempty_gradedEquiv
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.nonempty_gradedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.nonempty_gradedEquiv

#check TopComb.CochainFiltration.IsFiniteBetween.convergence
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.convergence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.convergence

#check TopComb.CochainFiltration.IsFiniteBetween.subsingleton_homology
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.subsingleton_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.subsingleton_homology

#check TopComb.CochainFiltration.finite_page
/--
info: 'TopComb.CochainFiltration.finite_page' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.finite_page

#check TopComb.CochainFiltration.subsingleton_page_of_subsingleton
/--
info: 'TopComb.CochainFiltration.subsingleton_page_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.subsingleton_page_of_subsingleton

#check TopComb.CochainFiltration.IsFiniteBetween.finite_finrankSupport_page
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.finite_finrankSupport_page' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.finite_finrankSupport_page

#check TopComb.CochainFiltration.IsFiniteBetween.exists_diagonalRank_eq
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.exists_diagonalRank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.exists_diagonalRank_eq

#check TopComb.CochainFiltration.IsFiniteBetween.finrank_homology_le
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.finrank_homology_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.finrank_homology_le

#check TopComb.CochainFiltration.IsFiniteBetween.le_finrank_homology_sub
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.le_finrank_homology_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.le_finrank_homology_sub

#check TopComb.CochainFiltration.IsFiniteBetween.finrank_homology_eq
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.finrank_homology_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.finrank_homology_eq

#check TopComb.CochainFiltration.IsFiniteBetween.bigradedEulerChar_page
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.bigradedEulerChar_page' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.bigradedEulerChar_page

#check TopComb.CochainFiltration.IsFiniteBetween.bigradedEulerChar_page_eq_eulerChar
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.bigradedEulerChar_page_eq_eulerChar'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.bigradedEulerChar_page_eq_eulerChar

#check TopComb.homologyExtendEquiv
/--
info: 'TopComb.homologyExtendEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyExtendEquiv

#check TopComb.subsingleton_extend_X
/--
info: 'TopComb.subsingleton_extend_X' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_extend_X

#check TopComb.subsingleton_extend_homology
/--
info: 'TopComb.subsingleton_extend_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_extend_homology

#check TopComb.finsum_eq_finsum_comp_embedding
/--
info: 'TopComb.finsum_eq_finsum_comp_embedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_eq_finsum_comp_embedding

#check TopComb.finsum_negOnePow_extend_X
/--
info: 'TopComb.finsum_negOnePow_extend_X' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_negOnePow_extend_X

#check TopComb.finsum_negOnePow_extend_homology
/--
info: 'TopComb.finsum_negOnePow_extend_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_negOnePow_extend_homology

#check TopComb.CochainFiltration.ofEmbeddingRestrict
/--
info: 'TopComb.CochainFiltration.ofEmbeddingRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.ofEmbeddingRestrict

#check TopComb.CochainFiltration.extendEquiv_ofEmbeddingRestrict
/--
info: 'TopComb.CochainFiltration.extendEquiv_ofEmbeddingRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.extendEquiv_ofEmbeddingRestrict

#check TopComb.CochainFiltration.ofEmbeddingMapF
/--
info: 'TopComb.CochainFiltration.ofEmbeddingMapF' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.ofEmbeddingMapF

#check TopComb.CochainFiltration.ofEmbeddingMapF_eq
/--
info: 'TopComb.CochainFiltration.ofEmbeddingMapF_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.ofEmbeddingMapF_eq

#check TopComb.CochainFiltration.d_ofEmbeddingMapF
/--
info: 'TopComb.CochainFiltration.d_ofEmbeddingMapF' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.d_ofEmbeddingMapF

#check TopComb.CochainFiltration.ofEmbeddingMap
/--
info: 'TopComb.CochainFiltration.ofEmbeddingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.ofEmbeddingMap

#check TopComb.CochainFiltration.surjective_ofEmbeddingMap
/--
info: 'TopComb.CochainFiltration.surjective_ofEmbeddingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.surjective_ofEmbeddingMap

#check TopComb.CochainFiltration.ofEmbeddingMap_eq_zero_iff
/--
info: 'TopComb.CochainFiltration.ofEmbeddingMap_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.ofEmbeddingMap_eq_zero_iff

#check TopComb.CochainFiltration.firstPageEquivOfEmbedding
/--
info: 'TopComb.CochainFiltration.firstPageEquivOfEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.firstPageEquivOfEmbedding

#check TopComb.CochainFiltration.zerothPageEquivOfEmbedding
/--
info: 'TopComb.CochainFiltration.zerothPageEquivOfEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.zerothPageEquivOfEmbedding

#check TopComb.CochainFiltration.neg_rel_iff
/--
info: 'TopComb.CochainFiltration.neg_rel_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.neg_rel_iff

#check TopComb.CochainFiltration.homologicalSpectralSequence
/--
info: 'TopComb.CochainFiltration.homologicalSpectralSequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.homologicalSpectralSequence

#check TopComb.CochainFiltration.homologicalPageIso
/--
info: 'TopComb.CochainFiltration.homologicalPageIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.homologicalPageIso

#check TopComb.CochainFiltration.homologicalPageIso_comm
/--
info: 'TopComb.CochainFiltration.homologicalPageIso_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.homologicalPageIso_comm

#check TopComb.CochainFiltration.homologicalPageIsoTauCeti
/--
info: 'TopComb.CochainFiltration.homologicalPageIsoTauCeti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.homologicalPageIsoTauCeti

#check TopComb.CochainFiltration.diagonalRank_homologicalPage
/--
info: 'TopComb.CochainFiltration.diagonalRank_homologicalPage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.diagonalRank_homologicalPage

#check TopComb.CochainFiltration.bigradedEulerChar_homologicalPage
/--
info: 'TopComb.CochainFiltration.bigradedEulerChar_homologicalPage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.bigradedEulerChar_homologicalPage

#check TopComb.ChainFiltration
/--
info: 'TopComb.ChainFiltration' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainFiltration

#check TopComb.ChainFiltration.cochain
/--
info: 'TopComb.ChainFiltration.cochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainFiltration.cochain

#check TopComb.ChainFiltration.spectralSequence
/--
info: 'TopComb.ChainFiltration.spectralSequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainFiltration.spectralSequence

#check TopComb.ChainFiltration.IsFiniteBetween
/--
info: 'TopComb.ChainFiltration.IsFiniteBetween' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainFiltration.IsFiniteBetween

#check TopComb.ChainFiltration.IsFiniteBetween.cochain
/--
info: 'TopComb.ChainFiltration.IsFiniteBetween.cochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainFiltration.IsFiniteBetween.cochain

#check TopComb.ChainFiltration.IsFiniteBetween.subsingleton_page
/--
info: 'TopComb.ChainFiltration.IsFiniteBetween.subsingleton_page' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainFiltration.IsFiniteBetween.subsingleton_page

#check TopComb.ChainFiltration.firstPageEquiv
/--
info: 'TopComb.ChainFiltration.firstPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainFiltration.firstPageEquiv

#check TopComb.ChainFiltration.IsFiniteBetween.subsingleton_homology
/--
info: 'TopComb.ChainFiltration.IsFiniteBetween.subsingleton_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainFiltration.IsFiniteBetween.subsingleton_homology

#check TopComb.ChainFiltration.IsFiniteBetween.exists_diagonalRank_eq
/--
info: 'TopComb.ChainFiltration.IsFiniteBetween.exists_diagonalRank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainFiltration.IsFiniteBetween.exists_diagonalRank_eq

#check TopComb.ChainFiltration.IsFiniteBetween.finrank_homology_le
/--
info: 'TopComb.ChainFiltration.IsFiniteBetween.finrank_homology_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainFiltration.IsFiniteBetween.finrank_homology_le

#check TopComb.ChainFiltration.IsFiniteBetween.bigradedEulerChar_page
/--
info: 'TopComb.ChainFiltration.IsFiniteBetween.bigradedEulerChar_page' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainFiltration.IsFiniteBetween.bigradedEulerChar_page

#check TopComb.CochainFiltration.extendMap_extendEquiv
/--
info: 'TopComb.CochainFiltration.extendMap_extendEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.extendMap_extendEquiv

#check TopComb.CochainFiltration.isMap_extendMap
/--
info: 'TopComb.CochainFiltration.isMap_extendMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.isMap_extendMap

#check TopComb.CochainFiltration.bijective_homologyMap_of_embedding
/--
info: 'TopComb.CochainFiltration.bijective_homologyMap_of_embedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.bijective_homologyMap_of_embedding

#check TopComb.simplexFunctions
/--
info: 'TopComb.simplexFunctions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexFunctions

#check TopComb.cellCobd
/--
info: 'TopComb.cellCobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCobd

#check TopComb.cellCobd_apply
/--
info: 'TopComb.cellCobd_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCobd_apply

#check TopComb.cellCobd_cellCobd
/--
info: 'TopComb.cellCobd_cellCobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCobd_cellCobd

#check TopComb.cellFunctions
/--
info: 'TopComb.cellFunctions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellFunctions

#check TopComb.mem_cellFunctions
/--
info: 'TopComb.mem_cellFunctions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_cellFunctions

#check TopComb.cellFunctions_anti
/--
info: 'TopComb.cellFunctions_anti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellFunctions_anti

#check TopComb.cellCobd_eq_zero_of_mem_degenerate
/--
info: 'TopComb.cellCobd_eq_zero_of_mem_degenerate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCobd_eq_zero_of_mem_degenerate

#check TopComb.cellCobd_mem
/--
info: 'TopComb.cellCobd_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCobd_mem

#check TopComb.cellCochains
/--
info: 'TopComb.cellCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCochains

#check TopComb.cellCochains_d_apply
/--
info: 'TopComb.cellCochains_d_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCochains_d_apply

#check TopComb.cellCochains_d_coe
/--
info: 'TopComb.cellCochains_d_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCochains_d_coe

#check TopComb.cellCochainsMap
/--
info: 'TopComb.cellCochainsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCochainsMap

#check TopComb.cellCochainsMap_f_apply
/--
info: 'TopComb.cellCochainsMap_f_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCochainsMap_f_apply

#check TopComb.cellFiltrationSub
/--
info: 'TopComb.cellFiltrationSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellFiltrationSub

#check TopComb.mem_cellFiltrationSub
/--
info: 'TopComb.mem_cellFiltrationSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_cellFiltrationSub

#check TopComb.cellFiltrationSub_anti
/--
info: 'TopComb.cellFiltrationSub_anti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellFiltrationSub_anti

#check TopComb.cellFiltrationSub_d_mem
/--
info: 'TopComb.cellFiltrationSub_d_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellFiltrationSub_d_mem

#check TopComb.cellFiltration
/--
info: 'TopComb.cellFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellFiltration

#check TopComb.isFiniteBetween_cellFiltration
/--
info: 'TopComb.isFiniteBetween_cellFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteBetween_cellFiltration

#check TopComb.cellStage
/--
info: 'TopComb.cellStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellStage

#check TopComb.cellRestrict
/--
info: 'TopComb.cellRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellRestrict

#check TopComb.cellRestrict_apply
/--
info: 'TopComb.cellRestrict_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellRestrict_apply

#check TopComb.cellRestrict_d
/--
info: 'TopComb.cellRestrict_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellRestrict_d

#check TopComb.cellRestrict_eq_zero_iff
/--
info: 'TopComb.cellRestrict_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellRestrict_eq_zero_iff

#check TopComb.surjective_cellRestrict
/--
info: 'TopComb.surjective_cellRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_cellRestrict

#check TopComb.cellPageZeroEquiv
/--
info: 'TopComb.cellPageZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellPageZeroEquiv

#check TopComb.cellPageOneEquiv
/--
info: 'TopComb.cellPageOneEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellPageOneEquiv

#check TopComb.skeleta
/--
info: 'TopComb.skeleta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeleta

#check TopComb.skeleta_of_neg
/--
info: 'TopComb.skeleta_of_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeleta_of_neg

#check TopComb.cellFiltrationSub_skeleta
/--
info: 'TopComb.cellFiltrationSub_skeleta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellFiltrationSub_skeleta

#check TopComb.pullbackFiltration
/--
info: 'TopComb.pullbackFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullbackFiltration

#check TopComb.mem_pullbackFiltration
/--
info: 'TopComb.mem_pullbackFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_pullbackFiltration

#check TopComb.cellPull
/--
info: 'TopComb.cellPull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellPull

#check TopComb.cellExtendMap
/--
info: 'TopComb.cellExtendMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellExtendMap

#check TopComb.isMap_cellCochainsMap
/--
info: 'TopComb.isMap_cellCochainsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMap_cellCochainsMap

#check TopComb.bijective_homologyMap_cellCochainsMap
/--
info: 'TopComb.bijective_homologyMap_cellCochainsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_homologyMap_cellCochainsMap

#check TopComb.CellsOutside
/--
info: 'TopComb.CellsOutside' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellsOutside

#check TopComb.cellFunctionsEquiv
/--
info: 'TopComb.cellFunctionsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellFunctionsEquiv

#check TopComb.finite_cellCochains_X
/--
info: 'TopComb.finite_cellCochains_X' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_cellCochains_X

#check TopComb.subsingleton_cellCochains_X
/--
info: 'TopComb.subsingleton_cellCochains_X' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cellCochains_X

#check TopComb.finrank_cellCochains_X
/--
info: 'TopComb.finrank_cellCochains_X' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_cellCochains_X

#check TopComb.finrank_cellPageZero
/--
info: 'TopComb.finrank_cellPageZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_cellPageZero

#check TopComb.subsingleton_extend_cellCochains_X
/--
info: 'TopComb.subsingleton_extend_cellCochains_X' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_extend_cellCochains_X

#check TopComb.finite_extend_cellCochains_X
/--
info: 'TopComb.finite_extend_cellCochains_X' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_extend_cellCochains_X

#check TopComb.bigradedEulerChar_cellPage
/--
info: 'TopComb.bigradedEulerChar_cellPage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bigradedEulerChar_cellPage

#check TopComb.finsum_finrank_cellCochains_homology
/--
info: 'TopComb.finsum_finrank_cellCochains_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_finrank_cellCochains_homology

#check TopComb.cellValues
/--
info: 'TopComb.cellValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellValues

#check TopComb.cellValues_apply
/--
info: 'TopComb.cellValues_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellValues_apply

#check TopComb.bijective_cellValues
/--
info: 'TopComb.bijective_cellValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_cellValues

#check TopComb.cellValues_d
/--
info: 'TopComb.cellValues_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellValues_d

#check TopComb.cellCochainsIso
/--
info: 'TopComb.cellCochainsIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCochainsIso

#check TopComb.cellCochainsHomologyEquiv
/--
info: 'TopComb.cellCochainsHomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCochainsHomologyEquiv

#check TopComb.cellCochainsHomologyDualEquiv
/--
info: 'TopComb.cellCochainsHomologyDualEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCochainsHomologyDualEquiv

#check TopComb.subsingleton_cellCochains_homology_iff
/--
info: 'TopComb.subsingleton_cellCochains_homology_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cellCochains_homology_iff

#check TopComb.finrank_cellCochains_homology
/--
info: 'TopComb.finrank_cellCochains_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_cellCochains_homology

#check TopComb.finite_nerve_of_isAcyclicCat
/--
info: 'TopComb.finite_nerve_of_isAcyclicCat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_nerve_of_isAcyclicCat

#check TopComb.cellCohomology
/--
info: 'TopComb.cellCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCohomology

#check TopComb.cellCohomologyNatEquiv
/--
info: 'TopComb.cellCohomologyNatEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellCohomologyNatEquiv

#check TopComb.subsingleton_cellCohomology_of_neg
/--
info: 'TopComb.subsingleton_cellCohomology_of_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cellCohomology_of_neg

#check TopComb.cellConvergence
/--
info: 'TopComb.cellConvergence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellConvergence

#check TopComb.finite_cellPage
/--
info: 'TopComb.finite_cellPage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_cellPage

#check TopComb.bigradedEulerChar_page_of_convergence
/--
info: 'TopComb.bigradedEulerChar_page_of_convergence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bigradedEulerChar_page_of_convergence
