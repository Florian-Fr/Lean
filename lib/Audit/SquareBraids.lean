import TopComb.SquareBraids.GridGroup
import TopComb.SquareBraids.Unify

/-! # The one-hole grid and the reduced two-row presentation -/

#check TopComb.SquareBraids.Cell.card_support
/-- info: 'TopComb.SquareBraids.Cell.card_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.Cell.card_support

#check TopComb.SquareBraids.Cell.card_bound
/-- info: 'TopComb.SquareBraids.Cell.card_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.Cell.card_bound

#check TopComb.SquareBraids.Cell.room
/-- info: 'TopComb.SquareBraids.Cell.room' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.Cell.room

#check TopComb.SquareBraids.Cell.crowded
/-- info: 'TopComb.SquareBraids.Cell.crowded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.Cell.crowded

#check TopComb.SquareBraids.Cell.vacant_count
/-- info: 'TopComb.SquareBraids.Cell.vacant_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.Cell.vacant_count

#check TopComb.SquareBraids.Cell.flip_flip
/-- info: 'TopComb.SquareBraids.Cell.flip_flip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.Cell.flip_flip

#check TopComb.SquareBraids.Cell.flip_le
/-- info: 'TopComb.SquareBraids.Cell.flip_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.Cell.flip_le

#check TopComb.SquareBraids.duality
/-- info: 'TopComb.SquareBraids.duality' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.duality

#check TopComb.SquareBraids.crowdedIso
/-- info: 'TopComb.SquareBraids.crowdedIso' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.crowdedIso

#check TopComb.SquareBraids.holes
/-- info: 'TopComb.SquareBraids.holes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.holes

#check TopComb.SquareBraids.supported
/-- info: 'TopComb.SquareBraids.supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.supported

#check TopComb.SquareBraids.support_le
/-- info: 'TopComb.SquareBraids.support_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.support_le

#check TopComb.SquareBraids.particle
/-- info: 'TopComb.SquareBraids.particle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.particle

#check TopComb.SquareBraids.vacancy
/-- info: 'TopComb.SquareBraids.vacancy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.vacancy

#check TopComb.SquareBraids.listArcs_bijective
/-- info: 'TopComb.SquareBraids.listArcs_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.listArcs_bijective

#check TopComb.SquareBraids.arc_count
/-- info: 'TopComb.SquareBraids.arc_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.arc_count

#check TopComb.SquareBraids.box_card
/-- info: 'TopComb.SquareBraids.box_card' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.box_card

#check TopComb.SquareBraids.squareBoard
/-- info: 'TopComb.SquareBraids.squareBoard' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.squareBoard

#check TopComb.SquareBraids.grid_count
/-- info: 'TopComb.SquareBraids.grid_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.grid_count

#check TopComb.SquareBraids.no_relations
/-- info: 'TopComb.SquareBraids.no_relations' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.no_relations

#check TopComb.SquareBraids.graphGroup
/-- info: 'TopComb.SquareBraids.graphGroup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.graphGroup

#check TopComb.SquareBraids.connected
/-- info: 'TopComb.SquareBraids.connected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.connected

#check TopComb.SquareBraids.sites
/-- info: 'TopComb.SquareBraids.sites' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.sites

#check TopComb.SquareBraids.rank
/-- info: 'TopComb.SquareBraids.rank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.rank

#check TopComb.SquareBraids.oneHole
/-- info: 'TopComb.SquareBraids.oneHole' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.oneHole

#check TopComb.SquareBraids.gridGroup
/-- info: 'TopComb.SquareBraids.gridGroup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.gridGroup

#check TopComb.SquareBraids.plain
/-- info: 'TopComb.SquareBraids.plain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.plain

#check TopComb.SquareBraids.swapped
/-- info: 'TopComb.SquareBraids.swapped' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.swapped

#check TopComb.SquareBraids.before_swap
/-- info: 'TopComb.SquareBraids.before_swap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.before_swap

#check TopComb.SquareBraids.conj_iff
/-- info: 'TopComb.SquareBraids.conj_iff' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.conj_iff

#check TopComb.SquareBraids.tail_iff
/-- info: 'TopComb.SquareBraids.tail_iff' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.tail_iff

#check TopComb.SquareBraids.ordinary_delta
/-- info: 'TopComb.SquareBraids.ordinary_delta' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.ordinary_delta

#check TopComb.SquareBraids.special_iff
/-- info: 'TopComb.SquareBraids.special_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.special_iff

#check TopComb.SquareBraids.Raw.distant
/-- info: 'TopComb.SquareBraids.Raw.distant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.Raw.distant

#check TopComb.SquareBraids.Distant.ordinary
/-- info: 'TopComb.SquareBraids.Distant.ordinary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.Distant.ordinary

#check TopComb.SquareBraids.raw_iff
/-- info: 'TopComb.SquareBraids.raw_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.raw_iff

#check TopComb.SquareBraids.ordinary_step
/-- info: 'TopComb.SquareBraids.ordinary_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.ordinary_step

#check TopComb.SquareBraids.pair_step
/-- info: 'TopComb.SquareBraids.pair_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.pair_step

#check TopComb.SquareBraids.decode_encode
/-- info: 'TopComb.SquareBraids.decode_encode' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.decode_encode

#check TopComb.SquareBraids.encode_decode
/-- info: 'TopComb.SquareBraids.encode_decode' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.encode_decode

#check TopComb.SquareBraids.proposition71
/-- info: 'TopComb.SquareBraids.proposition71' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.proposition71

#check TopComb.SquareBraids.raw_words_iff
/-- info: 'TopComb.SquareBraids.raw_words_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.raw_words_iff

#check TopComb.SquareBraids.ra_words_iff
/-- info: 'TopComb.SquareBraids.ra_words_iff' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.ra_words_iff

#check TopComb.SquareBraids.left_raw
/-- info: 'TopComb.SquareBraids.left_raw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.left_raw

#check TopComb.SquareBraids.right_ra
/-- info: 'TopComb.SquareBraids.right_ra' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.right_ra

#check TopComb.SquareBraids.forward_apply
/-- info: 'TopComb.SquareBraids.forward_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.forward_apply

#check TopComb.SquareBraids.backward_apply
/-- info: 'TopComb.SquareBraids.backward_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.backward_apply

#check TopComb.SquareBraids.backward_forward
/-- info: 'TopComb.SquareBraids.backward_forward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.backward_forward

#check TopComb.SquareBraids.forward_backward
/-- info: 'TopComb.SquareBraids.forward_backward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.forward_backward

#check TopComb.SquareBraids.change
/-- info: 'TopComb.SquareBraids.change' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.change

#check TopComb.SquareBraids.presentation
/-- info: 'TopComb.SquareBraids.presentation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.presentation

#check TopComb.SquareBraids.presentation_apply
/-- info: 'TopComb.SquareBraids.presentation_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.presentation_apply

#check TopComb.SquareBraids.move_iff
/-- info: 'TopComb.SquareBraids.move_iff' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.move_iff

#check TopComb.SquareBraids.jump
/-- info: 'TopComb.SquareBraids.jump' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.jump

#check TopComb.SquareBraids.propagate
/-- info: 'TopComb.SquareBraids.propagate' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.propagate

#check TopComb.SquareBraids.at_anchor
/-- info: 'TopComb.SquareBraids.at_anchor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.at_anchor

#check TopComb.SquareBraids.Raw.all
/-- info: 'TopComb.SquareBraids.Raw.all' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.Raw.all

#check TopComb.SquareBraids.anchor_bound
/-- info: 'TopComb.SquareBraids.anchor_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.anchor_bound

#check TopComb.SquareBraids.parameters
/-- info: 'TopComb.SquareBraids.parameters' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.parameters

#check TopComb.SquareBraids.at_factor
/-- info: 'TopComb.SquareBraids.at_factor' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.at_factor

#check TopComb.SquareBraids.Raw.reduced
/-- info: 'TopComb.SquareBraids.Raw.reduced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.Raw.reduced

#check TopComb.SquareBraids.reduced_iff
/-- info: 'TopComb.SquareBraids.reduced_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.reduced_iff

#check TopComb.SquareBraids.reduced_words_iff
/-- info: 'TopComb.SquareBraids.reduced_words_iff' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.reduced_words_iff

#check TopComb.SquareBraids.closure
/-- info: 'TopComb.SquareBraids.closure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.closure

#check TopComb.SquareBraids.projection
/-- info: 'TopComb.SquareBraids.projection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.projection

#check TopComb.SquareBraids.projection_apply
/-- info: 'TopComb.SquareBraids.projection_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.projection_apply

#check TopComb.SquareBraids.reduced
/-- info: 'TopComb.SquareBraids.reduced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.reduced

#check TopComb.SquareBraids.reduced_apply
/-- info: 'TopComb.SquareBraids.reduced_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.reduced_apply

#check TopComb.SquareBraids.canonical
/-- info: 'TopComb.SquareBraids.canonical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.canonical

#check TopComb.SquareBraids.minimum
/-- info: 'TopComb.SquareBraids.minimum' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.minimum

#check TopComb.SquareBraids.previous
/-- info: 'TopComb.SquareBraids.previous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.previous

#check TopComb.SquareBraids.base_expand
/-- info: 'TopComb.SquareBraids.base_expand' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.base_expand

#check TopComb.SquareBraids.generation
/-- info: 'TopComb.SquareBraids.generation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.generation

#check TopComb.SquareBraids.conjugate_eq
/-- info: 'TopComb.SquareBraids.conjugate_eq' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.conjugate_eq

#check TopComb.SquareBraids.move_tail
/-- info: 'TopComb.SquareBraids.move_tail' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.move_tail

#check TopComb.SquareBraids.translate
/-- info: 'TopComb.SquareBraids.translate' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.translate

#check TopComb.SquareBraids.expanded_iff
/-- info: 'TopComb.SquareBraids.expanded_iff' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.expanded_iff

#check TopComb.SquareBraids.unified_iff
/-- info: 'TopComb.SquareBraids.unified_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.unified_iff

#check TopComb.SquareBraids.valid_indices
/-- info: 'TopComb.SquareBraids.valid_indices' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.valid_indices

#check TopComb.SquareBraids.unified_reduced
/-- info: 'TopComb.SquareBraids.unified_reduced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.unified_reduced

#check TopComb.SquareBraids.inverse
/-- info: 'TopComb.SquareBraids.inverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SquareBraids.inverse
