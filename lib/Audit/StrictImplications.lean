module

import TopComb.StrictImplications.Overview

/-! # Axiom audit of the library: strict implications between classes of simplicial complexes

Prints the statements of `TopComb/StrictImplications` (certificates given by bit masks, a criterion
for complexes that are not shellable, Rudin's ball, a collapsible complex that is not nonevasive, an
acyclic complex that is not simply connected, the dunce hat) and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/StrictImplications.lean`. -/

#check @TopComb.StrictImplications.IsConstructible.neg_one_pow_mul_reducedEulerChar_nonneg
/--
info: 'TopComb.StrictImplications.IsConstructible.neg_one_pow_mul_reducedEulerChar_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.IsConstructible.neg_one_pow_mul_reducedEulerChar_nonneg

#check @TopComb.StrictImplications.eulerChar_link_sdiff
/--
info: 'TopComb.StrictImplications.eulerChar_link_sdiff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.eulerChar_link_sdiff

#check @TopComb.StrictImplications.not_isShellable_of_link
/--
info: 'TopComb.StrictImplications.not_isShellable_of_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.not_isShellable_of_link

#check @TopComb.StrictImplications.eulerChar_link_of_mem_boundary
/--
info: 'TopComb.StrictImplications.eulerChar_link_of_mem_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.eulerChar_link_of_mem_boundary

#check @TopComb.StrictImplications.not_isShellable_of_isCombinatorialBall
/--
info: 'TopComb.StrictImplications.not_isShellable_of_isCombinatorialBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.not_isShellable_of_isCombinatorialBall

#check @TopComb.StrictImplications.checkCards_iff
/--
info: 'TopComb.StrictImplications.checkCards_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.checkCards_iff

#check @TopComb.StrictImplications.oppLE_iff
/--
info: 'TopComb.StrictImplications.oppLE_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.oppLE_iff

#check @TopComb.StrictImplications.maskFace_injOn
/--
info: 'TopComb.StrictImplications.maskFace_injOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.maskFace_injOn

#check @TopComb.StrictImplications.ofMasks_congr
/--
info: 'TopComb.StrictImplications.ofMasks_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.ofMasks_congr

#check @TopComb.StrictImplications.ofMasks_mono
/--
info: 'TopComb.StrictImplications.ofMasks_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.ofMasks_mono

#check @TopComb.StrictImplications.maskFace_mem_ofMasks
/--
info: 'TopComb.StrictImplications.maskFace_mem_ofMasks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.maskFace_mem_ofMasks

#check @TopComb.StrictImplications.exists_eq_maskFace
/--
info: 'TopComb.StrictImplications.exists_eq_maskFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.exists_eq_maskFace

#check @TopComb.StrictImplications.checkAttach_iff
/--
info: 'TopComb.StrictImplications.checkAttach_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.checkAttach_iff

#check @TopComb.StrictImplications.shellingExtends_ofMasks
/--
info: 'TopComb.StrictImplications.shellingExtends_ofMasks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.shellingExtends_ofMasks

#check @TopComb.StrictImplications.ofMasks_nil
/--
info: 'TopComb.StrictImplications.ofMasks_nil' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.ofMasks_nil

#check @TopComb.StrictImplications.shellingExtends_bot_ofMasks
/--
info: 'TopComb.StrictImplications.shellingExtends_bot_ofMasks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.shellingExtends_bot_ofMasks

#check @TopComb.StrictImplications.isShellable_ofMasks
/--
info: 'TopComb.StrictImplications.isShellable_ofMasks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.isShellable_ofMasks

#check @TopComb.StrictImplications.checkClosed_iff
/--
info: 'TopComb.StrictImplications.checkClosed_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.checkClosed_iff

#check @TopComb.StrictImplications.isCombinatorialSphere_ofMasks
/--
info: 'TopComb.StrictImplications.isCombinatorialSphere_ofMasks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.isCombinatorialSphere_ofMasks

#check @TopComb.StrictImplications.isCombinatorialBall_ofMasks_of_complement
/--
info: 'TopComb.StrictImplications.isCombinatorialBall_ofMasks_of_complement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.isCombinatorialBall_ofMasks_of_complement

#check @TopComb.StrictImplications.isFreeSide_iff
/--
info: 'TopComb.StrictImplications.isFreeSide_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.isFreeSide_iff

#check @TopComb.StrictImplications.not_isShellable_ofMasks
/--
info: 'TopComb.StrictImplications.not_isShellable_ofMasks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.not_isShellable_ofMasks

#check @TopComb.StrictImplications.mem_rudinBall
/--
info: 'TopComb.StrictImplications.mem_rudinBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.mem_rudinBall

#check @TopComb.StrictImplications.rudinBall_eq_ofMasks
/--
info: 'TopComb.StrictImplications.rudinBall_eq_ofMasks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.rudinBall_eq_ofMasks

#check @TopComb.StrictImplications.isCombinatorialBall_rudinBall
/--
info: 'TopComb.StrictImplications.isCombinatorialBall_rudinBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.isCombinatorialBall_rudinBall

#check @TopComb.StrictImplications.nonempty_homeomorph_rudinBall
/--
info: 'TopComb.StrictImplications.nonempty_homeomorph_rudinBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.nonempty_homeomorph_rudinBall

#check @TopComb.StrictImplications.not_isShellable_rudinBall
/--
info: 'TopComb.StrictImplications.not_isShellable_rudinBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.not_isShellable_rudinBall

#check @TopComb.StrictImplications.reducedEulerChar_tenTriangles
/--
info: 'TopComb.StrictImplications.reducedEulerChar_tenTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.reducedEulerChar_tenTriangles

#check @TopComb.StrictImplications.reducedEulerChar_link_tenTriangles
/--
info: 'TopComb.StrictImplications.reducedEulerChar_link_tenTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.reducedEulerChar_link_tenTriangles

#check @TopComb.StrictImplications.collapsible_tenTriangles
/--
info: 'TopComb.StrictImplications.collapsible_tenTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.collapsible_tenTriangles

#check @TopComb.StrictImplications.not_isNonevasive_tenTriangles
/--
info: 'TopComb.StrictImplications.not_isNonevasive_tenTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.not_isNonevasive_tenTriangles

#check @TopComb.StrictImplications.isConnBelow_one_poly
/--
info: 'TopComb.StrictImplications.isConnBelow_one_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.isConnBelow_one_poly

#check @TopComb.StrictImplications.card_add_card_le_of_mem_link
/--
info: 'TopComb.StrictImplications.card_add_card_le_of_mem_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.card_add_card_le_of_mem_link

#check @TopComb.StrictImplications.isCohenMacaulay_of_link_singleton
/--
info: 'TopComb.StrictImplications.isCohenMacaulay_of_link_singleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.isCohenMacaulay_of_link_singleton

#check @TopComb.StrictImplications.isHomotopyCohenMacaulay_of_link_singleton
/--
info: 'TopComb.StrictImplications.isHomotopyCohenMacaulay_of_link_singleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.isHomotopyCohenMacaulay_of_link_singleton

#check @TopComb.StrictImplications.eulerChar_sup_add_inf
/--
info: 'TopComb.StrictImplications.eulerChar_sup_add_inf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.eulerChar_sup_add_inf

#check @TopComb.StrictImplications.exists_unique_edge
/--
info: 'TopComb.StrictImplications.exists_unique_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.exists_unique_edge

#check @TopComb.StrictImplications.not_isConstructible_of_link_deletion
/--
info: 'TopComb.StrictImplications.not_isConstructible_of_link_deletion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.not_isConstructible_of_link_deletion

#check @TopComb.StrictImplications.link_ofMasks
/--
info: 'TopComb.StrictImplications.link_ofMasks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.link_ofMasks

#check @TopComb.StrictImplications.deletion_ofMasks
/--
info: 'TopComb.StrictImplications.deletion_ofMasks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.deletion_ofMasks

#check @TopComb.StrictImplications.reflTransGen_ofMasks
/--
info: 'TopComb.StrictImplications.reflTransGen_ofMasks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.reflTransGen_ofMasks

#check @TopComb.StrictImplications.dunceHat_eq_ofMasks
/--
info: 'TopComb.StrictImplications.dunceHat_eq_ofMasks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.dunceHat_eq_ofMasks

#check @TopComb.StrictImplications.card_le_of_mem_dunceHat
/--
info: 'TopComb.StrictImplications.card_le_of_mem_dunceHat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.card_le_of_mem_dunceHat

#check @TopComb.StrictImplications.contractibleSpace_poly_dunceHat
/--
info: 'TopComb.StrictImplications.contractibleSpace_poly_dunceHat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.contractibleSpace_poly_dunceHat

#check @TopComb.StrictImplications.isHomotopyCohenMacaulay_dunceHat
/--
info: 'TopComb.StrictImplications.isHomotopyCohenMacaulay_dunceHat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.isHomotopyCohenMacaulay_dunceHat

#check @TopComb.StrictImplications.reducedEulerChar_dunceHat
/--
info: 'TopComb.StrictImplications.reducedEulerChar_dunceHat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.reducedEulerChar_dunceHat

#check @TopComb.StrictImplications.not_isConstructible_dunceHat
/--
info: 'TopComb.StrictImplications.not_isConstructible_dunceHat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.not_isConstructible_dunceHat

#check @TopComb.StrictImplications.exists_maskFace_eq
/--
info: 'TopComb.StrictImplications.exists_maskFace_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.exists_maskFace_eq

#check @TopComb.StrictImplications.card_filter_lt_maskFace
/--
info: 'TopComb.StrictImplications.card_filter_lt_maskFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.card_filter_lt_maskFace

#check @TopComb.StrictImplications.card_maskFace
/--
info: 'TopComb.StrictImplications.card_maskFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.card_maskFace

#check @TopComb.StrictImplications.toChain_nil
/--
info: 'TopComb.StrictImplications.toChain_nil' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.toChain_nil

#check @TopComb.StrictImplications.toChain_cons
/--
info: 'TopComb.StrictImplications.toChain_cons' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.toChain_cons

#check @TopComb.StrictImplications.toChain_append
/--
info: 'TopComb.StrictImplications.toChain_append' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.toChain_append

#check @TopComb.StrictImplications.toChain_map_mul
/--
info: 'TopComb.StrictImplications.toChain_map_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.toChain_map_mul

#check @TopComb.StrictImplications.linearCombination_toChain
/--
info: 'TopComb.StrictImplications.linearCombination_toChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.linearCombination_toChain

#check @TopComb.StrictImplications.toChain_bdMask
/--
info: 'TopComb.StrictImplications.toChain_bdMask' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.toChain_bdMask

#check @TopComb.StrictImplications.toChain_eq_zero
/--
info: 'TopComb.StrictImplications.toChain_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.toChain_eq_zero

#check @TopComb.StrictImplications.isFaceMask_iff
/--
info: 'TopComb.StrictImplications.isFaceMask_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.isFaceMask_iff

#check @TopComb.StrictImplications.checkContractionAt_of_forall
/--
info: 'TopComb.StrictImplications.checkContractionAt_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.checkContractionAt_of_forall

#check @TopComb.StrictImplications.isAcyclicBelow_ofMasks
/--
info: 'TopComb.StrictImplications.isAcyclicBelow_ofMasks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.isAcyclicBelow_ofMasks

#check @TopComb.StrictImplications.mem_acyclicComplex
/--
info: 'TopComb.StrictImplications.mem_acyclicComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.mem_acyclicComplex

#check @TopComb.StrictImplications.acyclicComplex_eq_ofMasks
/--
info: 'TopComb.StrictImplications.acyclicComplex_eq_ofMasks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.acyclicComplex_eq_ofMasks

#check @TopComb.StrictImplications.card_acyclicTriangles
/--
info: 'TopComb.StrictImplications.card_acyclicTriangles' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.card_acyclicTriangles

#check @TopComb.StrictImplications.checkContraction_acyclicCertificate_zero
/--
info: 'TopComb.StrictImplications.checkContraction_acyclicCertificate_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.checkContraction_acyclicCertificate_zero

#check @TopComb.StrictImplications.checkContraction_acyclicCertificate_one
/--
info: 'TopComb.StrictImplications.checkContraction_acyclicCertificate_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.checkContraction_acyclicCertificate_one

#check @TopComb.StrictImplications.checkContraction_acyclicCertificate_two
/--
info: 'TopComb.StrictImplications.checkContraction_acyclicCertificate_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.checkContraction_acyclicCertificate_two

#check @TopComb.StrictImplications.checkContraction_acyclicCertificate_three
/--
info: 'TopComb.StrictImplications.checkContraction_acyclicCertificate_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.checkContraction_acyclicCertificate_three

#check @TopComb.StrictImplications.isAcyclicBelow_acyclicComplex
/--
info: 'TopComb.StrictImplications.isAcyclicBelow_acyclicComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.isAcyclicBelow_acyclicComplex

#check @TopComb.StrictImplications.edgeCocycleProd_eq_one
/--
info: 'TopComb.StrictImplications.edgeCocycleProd_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.edgeCocycleProd_eq_one

#check @TopComb.StrictImplications.acyclicLabel_acyclicLabel
/--
info: 'TopComb.StrictImplications.acyclicLabel_acyclicLabel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.acyclicLabel_acyclicLabel

#check @TopComb.StrictImplications.isEdgeCocycle_acyclicCocycle
/--
info: 'TopComb.StrictImplications.isEdgeCocycle_acyclicCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.isEdgeCocycle_acyclicCocycle

#check @TopComb.StrictImplications.not_simplyConnectedSpace_acyclicComplex
/--
info: 'TopComb.StrictImplications.not_simplyConnectedSpace_acyclicComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.not_simplyConnectedSpace_acyclicComplex

#check @TopComb.StrictImplications.not_contractibleSpace_acyclicComplex
/--
info: 'TopComb.StrictImplications.not_contractibleSpace_acyclicComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.not_contractibleSpace_acyclicComplex

#check @TopComb.StrictImplications.isCohenMacaulay_acyclicComplex
/--
info: 'TopComb.StrictImplications.isCohenMacaulay_acyclicComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.isCohenMacaulay_acyclicComplex

#check @TopComb.StrictImplications.not_isHomotopyCohenMacaulay_acyclicComplex
/--
info: 'TopComb.StrictImplications.not_isHomotopyCohenMacaulay_acyclicComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.not_isHomotopyCohenMacaulay_acyclicComplex

#check @TopComb.StrictImplications.exists_collapsible_not_isNonevasive
/--
info: 'TopComb.StrictImplications.exists_collapsible_not_isNonevasive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.exists_collapsible_not_isNonevasive

#check @TopComb.StrictImplications.exists_acyclic_not_contractible
/--
info: 'TopComb.StrictImplications.exists_acyclic_not_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.exists_acyclic_not_contractible

#check @TopComb.StrictImplications.exists_isHomotopyCohenMacaulay_not_isConstructible
/--
info: 'TopComb.StrictImplications.exists_isHomotopyCohenMacaulay_not_isConstructible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.exists_isHomotopyCohenMacaulay_not_isConstructible

#check @TopComb.StrictImplications.exists_isCohenMacaulay_not_isHomotopyCohenMacaulay
/--
info: 'TopComb.StrictImplications.exists_isCohenMacaulay_not_isHomotopyCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.exists_isCohenMacaulay_not_isHomotopyCohenMacaulay

#check @TopComb.StrictImplications.exists_ball_not_isShellable
/--
info: 'TopComb.StrictImplications.exists_ball_not_isShellable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrictImplications.exists_ball_not_isShellable
