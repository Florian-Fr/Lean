module

import TopComb.Cech.OrbitCylinderTaut
import TopComb.Cech.TripleBraid
import TopComb.Cech.OrbitCylinderBase
import TopComb.Cech.CircleRootsQuotient
import TopComb.Cech.SemifreeThom
import TopComb.Cech.SmithGysin
import TopComb.Cech.SmithGysinRational

/-! # Axiom audit of the library: the mapping cylinder of an orbit map in Čech cohomology

Prints the statements on the mapping cylinder `M_π` of an orbit map `π : X → X*` (the sets `F`
and `X'`, their homotopy types and the identifications of their Čech cohomology with that of `X`,
`X*` and `X^G`), the braid diagram of a triple with the braid lemma, and tautness at the fixed set
with the excision of a neighbourhood of it, the restriction of `M_π` over a subset of `X*`, the
fixed part of the braid on the `X*` side, the quotient of `M_π` by a finite subgroup with the
circle acting semifreely on `X/μ_N`, Lemma III.10.4 (semifree and rational) and the Smith–Gysin
sequence (Bredon, *Introduction to Compact Transformation Groups*, Section III.10), and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechSmithGysin.lean`. -/

#check @TopComb.MappingCylinder.mkCyl_preimage_image

/--
info: 'TopComb.MappingCylinder.mkCyl_preimage_image'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.mkCyl_preimage_image

#check @TopComb.MappingCylinder.mkBase_preimage_image

/--
info: 'TopComb.MappingCylinder.mkBase_preimage_image'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.mkBase_preimage_image

#check @TopComb.MappingCylinder.isClosed_mkCyl_image

/--
info: 'TopComb.MappingCylinder.isClosed_mkCyl_image'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.isClosed_mkCyl_image

#check @TopComb.MappingCylinder.isClosedEmbedding_mkCyl_comp

/--
info: 'TopComb.MappingCylinder.isClosedEmbedding_mkCyl_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.isClosedEmbedding_mkCyl_comp

#check @TopComb.MappingCylinder.isClosedMap_proj

/--
info: 'TopComb.MappingCylinder.isClosedMap_proj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.isClosedMap_proj

#check @TopComb.Cech.orbitMk

/--
info: 'TopComb.Cech.orbitMk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMk

#check @TopComb.Cech.OrbitCyl

/--
info: 'TopComb.Cech.OrbitCyl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrbitCyl

#check @TopComb.Cech.orbitCylOver

/--
info: 'TopComb.Cech.orbitCylOver' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylOver

#check @TopComb.Cech.orbitCylFixed

/--
info: 'TopComb.Cech.orbitCylFixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylFixed

#check @TopComb.Cech.orbitCylBottom

/--
info: 'TopComb.Cech.orbitCylBottom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylBottom

#check @TopComb.Cech.orbitCylAug

/--
info: 'TopComb.Cech.orbitCylAug' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylAug

#check @TopComb.Cech.orbitMk_apply

/--
info: 'TopComb.Cech.orbitMk_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMk_apply

#check @TopComb.Cech.isQuotientMap_orbitMk

/--
info: 'TopComb.Cech.isQuotientMap_orbitMk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isQuotientMap_orbitMk

#check @TopComb.Cech.mem_of_orbitMk_eq

/--
info: 'TopComb.Cech.mem_of_orbitMk_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_of_orbitMk_eq

#check @TopComb.Cech.eq_of_orbitMk_eq_of_mem_fixedPoints

/--
info: 'TopComb.Cech.eq_of_orbitMk_eq_of_mem_fixedPoints'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_of_orbitMk_eq_of_mem_fixedPoints

#check @TopComb.Cech.smul_fixedPoints_subset

/--
info: 'TopComb.Cech.smul_fixedPoints_subset' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_fixedPoints_subset

#check @TopComb.Cech.orbitMk_preimage_image

/--
info: 'TopComb.Cech.orbitMk_preimage_image'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMk_preimage_image

#check @TopComb.Cech.isClosed_orbitMk_image

/--
info: 'TopComb.Cech.isClosed_orbitMk_image'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_orbitMk_image

#check @TopComb.Cech.mkCyl_mem_orbitCylOver

/--
info: 'TopComb.Cech.mkCyl_mem_orbitCylOver'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mkCyl_mem_orbitCylOver

#check @TopComb.Cech.mkBase_mem_orbitCylOver

/--
info: 'TopComb.Cech.mkBase_mem_orbitCylOver'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mkBase_mem_orbitCylOver

#check @TopComb.Cech.orbitCylOver_eq_preimage

/--
info: 'TopComb.Cech.orbitCylOver_eq_preimage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylOver_eq_preimage

#check @TopComb.Cech.orbitCylOver_union

/--
info: 'TopComb.Cech.orbitCylOver_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylOver_union

#check @TopComb.Cech.orbitCylOver_empty

/--
info: 'TopComb.Cech.orbitCylOver_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylOver_empty

#check @TopComb.Cech.orbitCylOver_mono

/--
info: 'TopComb.Cech.orbitCylOver_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylOver_mono

#check @TopComb.Cech.orbitCylFixed_subset_orbitCylAug

/--
info: 'TopComb.Cech.orbitCylFixed_subset_orbitCylAug'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylFixed_subset_orbitCylAug

#check @TopComb.Cech.orbitCylBottom_subset_orbitCylAug

/--
info: 'TopComb.Cech.orbitCylBottom_subset_orbitCylAug'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylBottom_subset_orbitCylAug

#check @TopComb.Cech.incl_mem_orbitCylAug

/--
info: 'TopComb.Cech.incl_mem_orbitCylAug' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.incl_mem_orbitCylAug

#check @TopComb.Cech.incl_mem_orbitCylOver

/--
info: 'TopComb.Cech.incl_mem_orbitCylOver'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.incl_mem_orbitCylOver

#check @TopComb.Cech.proj_comp_incl_orbitMk

/--
info: 'TopComb.Cech.proj_comp_incl_orbitMk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.proj_comp_incl_orbitMk

#check @TopComb.Cech.augCyl

/--
info: 'TopComb.Cech.augCyl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.augCyl

#check @TopComb.Cech.mem_augCyl_mul

/--
info: 'TopComb.Cech.mem_augCyl_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_augCyl_mul

#check @TopComb.Cech.mkCyl_image_augCyl

/--
info: 'TopComb.Cech.mkCyl_image_augCyl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mkCyl_image_augCyl

#check @TopComb.Cech.isClosed_orbitCylOver

/--
info: 'TopComb.Cech.isClosed_orbitCylOver'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_orbitCylOver

#check @TopComb.Cech.isClosed_orbitCylBottom

/--
info: 'TopComb.Cech.isClosed_orbitCylBottom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_orbitCylBottom

#check @TopComb.Cech.range_fixedCyl

/--
info: 'TopComb.Cech.range_fixedCyl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_fixedCyl

#check @TopComb.Cech.range_augCyl

/--
info: 'TopComb.Cech.range_augCyl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_augCyl

#check @TopComb.Cech.isClosed_augCyl

/--
info: 'TopComb.Cech.isClosed_augCyl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_augCyl

#check @TopComb.Cech.isClosed_orbitCylFixed

/--
info: 'TopComb.Cech.isClosed_orbitCylFixed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_orbitCylFixed

#check @TopComb.Cech.isClosed_orbitCylAug

/--
info: 'TopComb.Cech.isClosed_orbitCylAug' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_orbitCylAug

#check @TopComb.Cech.isClosedEmbedding_fixedCyl

/--
info: 'TopComb.Cech.isClosedEmbedding_fixedCyl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedEmbedding_fixedCyl

#check @TopComb.Cech.orbitCylFixedHomeomorph

/--
info: 'TopComb.Cech.orbitCylFixedHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylFixedHomeomorph

#check @TopComb.Cech.coe_orbitCylFixedHomeomorph

/--
info: 'TopComb.Cech.coe_orbitCylFixedHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_orbitCylFixedHomeomorph

#check @TopComb.Cech.isClosedEmbedding_augCyl

/--
info: 'TopComb.Cech.isClosedEmbedding_augCyl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedEmbedding_augCyl

#check @TopComb.Cech.orbitCylAugHomeomorph

/--
info: 'TopComb.Cech.orbitCylAugHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylAugHomeomorph

#check @TopComb.Cech.coe_orbitCylAugHomeomorph

/--
info: 'TopComb.Cech.coe_orbitCylAugHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_orbitCylAugHomeomorph

#check @TopComb.Cech.cohomologyMap_id_eq_restrict

/--
info: 'TopComb.Cech.cohomologyMap_id_eq_restrict'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_id_eq_restrict

#check @TopComb.Cech.cohomologyInMap_congr

/--
info: 'TopComb.Cech.cohomologyInMap_congr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInMap_congr

#check @TopComb.Cech.cohomologyMap_congr_fun

/--
info: 'TopComb.Cech.cohomologyMap_congr_fun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_congr_fun

#check @TopComb.Cech.isIso_cohomologyMap_comp

/--
info: 'TopComb.Cech.isIso_cohomologyMap_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyMap_comp

#check @TopComb.Cech.isIso_cohomologyMap_homeomorph

/--
info: 'TopComb.Cech.isIso_cohomologyMap_homeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyMap_homeomorph

#check @TopComb.Cech.pieceHomeomorph

/--
info: 'TopComb.Cech.pieceHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pieceHomeomorph

#check @TopComb.Cech.isIso_cohomologyInMap_of_piece

/--
info: 'TopComb.Cech.isIso_cohomologyInMap_of_piece'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyInMap_of_piece

#check @TopComb.Cech.cohomologyIsoMappingCylinder

/--
info: 'TopComb.Cech.cohomologyIsoMappingCylinder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyIsoMappingCylinder

#check @TopComb.Cech.cohomologyIsoMappingCylinder_hom

/--
info: 'TopComb.Cech.cohomologyIsoMappingCylinder_hom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyIsoMappingCylinder_hom

#check @TopComb.Cech.cohomologyIsoMappingCylinder_inv

/--
info: 'TopComb.Cech.cohomologyIsoMappingCylinder_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyIsoMappingCylinder_inv

#check @TopComb.Cech.slide_mem_orbitCylOver

/--
info: 'TopComb.Cech.slide_mem_orbitCylOver'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.slide_mem_orbitCylOver

#check @TopComb.Cech.orbitMk_image_subset_mkBase_preimage

/--
info: 'TopComb.Cech.orbitMk_image_subset_mkBase_preimage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMk_image_subset_mkBase_preimage

#check @TopComb.Cech.orbitCylOver_subset_proj_preimage

/--
info: 'TopComb.Cech.orbitCylOver_subset_proj_preimage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylOver_subset_proj_preimage

#check @TopComb.Cech.cohomologyMap_proj_comp

/--
info: 'TopComb.Cech.cohomologyMap_proj_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_proj_comp

#check @TopComb.Cech.orbitCylOverIso

/--
info: 'TopComb.Cech.orbitCylOverIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylOverIso

#check @TopComb.Cech.orbitCylIso

/--
info: 'TopComb.Cech.orbitCylIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylIso

#check @TopComb.Cech.orbitCylOverIso_inv

/--
info: 'TopComb.Cech.orbitCylOverIso_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylOverIso_inv

#check @TopComb.Cech.orbitCylOverIso_inv_comp_eq

/--
info: 'TopComb.Cech.orbitCylOverIso_inv_comp_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylOverIso_inv_comp_eq

#check @TopComb.Cech.augCylBottom

/--
info: 'TopComb.Cech.augCylBottom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.augCylBottom

#check @TopComb.Cech.augCylProj

/--
info: 'TopComb.Cech.augCylProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.augCylProj

#check @TopComb.Cech.augCylHomotopy

/--
info: 'TopComb.Cech.augCylHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.augCylHomotopy

#check @TopComb.Cech.orbitCylAugIncl

/--
info: 'TopComb.Cech.orbitCylAugIncl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylAugIncl

#check @TopComb.Cech.coe_orbitCylAugIncl

/--
info: 'TopComb.Cech.coe_orbitCylAugIncl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_orbitCylAugIncl

#check @TopComb.Cech.orbitCylAugIncl_eq

/--
info: 'TopComb.Cech.orbitCylAugIncl_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylAugIncl_eq

#check @TopComb.Cech.augCylIso

/--
info: 'TopComb.Cech.augCylIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.augCylIso

#check @TopComb.Cech.isIso_cohomologyMap_orbitCylAugIncl

/--
info: 'TopComb.Cech.isIso_cohomologyMap_orbitCylAugIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyMap_orbitCylAugIncl

#check @TopComb.Cech.prodIntervalIso

/--
info: 'TopComb.Cech.prodIntervalIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.prodIntervalIso

#check @TopComb.Cech.orbitCylFixedIncl

/--
info: 'TopComb.Cech.orbitCylFixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylFixedIncl

#check @TopComb.Cech.coe_orbitCylFixedIncl

/--
info: 'TopComb.Cech.coe_orbitCylFixedIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_orbitCylFixedIncl

#check @TopComb.Cech.orbitCylFixedIncl_eq

/--
info: 'TopComb.Cech.orbitCylFixedIncl_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylFixedIncl_eq

#check @TopComb.Cech.isIso_cohomologyMap_orbitCylFixedIncl

/--
info: 'TopComb.Cech.isIso_cohomologyMap_orbitCylFixedIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyMap_orbitCylFixedIncl

#check @TopComb.Cech.isIso_cohomologyInMap_orbitCylAug

/--
info: 'TopComb.Cech.isIso_cohomologyInMap_orbitCylAug'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyInMap_orbitCylAug

#check @TopComb.Cech.isIso_cohomologyInMap_orbitCylFixed

/--
info: 'TopComb.Cech.isIso_cohomologyInMap_orbitCylFixed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyInMap_orbitCylFixed

#check @TopComb.Cech.cohomologyInMap_orbitCylAug_restrict

/--
info: 'TopComb.Cech.cohomologyInMap_orbitCylAug_restrict'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInMap_orbitCylAug_restrict

#check @TopComb.braid_exact₁

/--
info: 'TopComb.braid_exact₁' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.braid_exact₁

#check @TopComb.braid_exact₂

/--
info: 'TopComb.braid_exact₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.braid_exact₂

#check @TopComb.braid_exact₃

/--
info: 'TopComb.braid_exact₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.braid_exact₃

#check @TopComb.Cech.tripleBraidRestrict

/--
info: 'TopComb.Cech.tripleBraidRestrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tripleBraidRestrict

#check @TopComb.Cech.tripleBraidMap₁

/--
info: 'TopComb.Cech.tripleBraidMap₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tripleBraidMap₁

#check @TopComb.Cech.tripleBraidMap₂

/--
info: 'TopComb.Cech.tripleBraidMap₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tripleBraidMap₂

#check @TopComb.Cech.tripleBraidMap₃

/--
info: 'TopComb.Cech.tripleBraidMap₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tripleBraidMap₃

#check @TopComb.Cech.tripleBraid_restrict_comp

/--
info: 'TopComb.Cech.tripleBraid_restrict_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tripleBraid_restrict_comp

#check @TopComb.Cech.tripleBraid_toIn_restrict

/--
info: 'TopComb.Cech.tripleBraid_toIn_restrict'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tripleBraid_toIn_restrict

#check @TopComb.Cech.tripleBraid_connecting_restrict

/--
info: 'TopComb.Cech.tripleBraid_connecting_restrict'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tripleBraid_connecting_restrict

#check @TopComb.Cech.exact_tripleBraid₁

/--
info: 'TopComb.Cech.exact_tripleBraid₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_tripleBraid₁

#check @TopComb.Cech.exact_tripleBraid₂

/--
info: 'TopComb.Cech.exact_tripleBraid₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_tripleBraid₂

#check @TopComb.Cech.exact_tripleBraid₃

/--
info: 'TopComb.Cech.exact_tripleBraid₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_tripleBraid₃

#check @TopComb.Cech.tripleBraid_triangle

/--
info: 'TopComb.Cech.tripleBraid_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tripleBraid_triangle

#check @TopComb.Cech.tripleBraid_connecting

/--
info: 'TopComb.Cech.tripleBraid_connecting'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tripleBraid_connecting

#check @TopComb.Cech.comapTautDiagram

/--
info: 'TopComb.Cech.comapTautDiagram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.comapTautDiagram

#check @TopComb.Cech.comapTautCocone

/--
info: 'TopComb.Cech.comapTautCocone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.comapTautCocone

#check @TopComb.Cech.TautSystem.isIso_desc_comap

/--
info: 'TopComb.Cech.TautSystem.isIso_desc_comap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TautSystem.isIso_desc_comap

#check @TopComb.Cech.TautSystem.comapColimitIso

/--
info: 'TopComb.Cech.TautSystem.comapColimitIso'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TautSystem.comapColimitIso

#check @TopComb.Cech.TautSystem.ι_comapColimitIso_hom

/--
info: 'TopComb.Cech.TautSystem.ι_comapColimitIso_hom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TautSystem.ι_comapColimitIso_hom

#check @TopComb.Cech.tautSystem_union_of_subset

/--
info: 'TopComb.Cech.tautSystem_union_of_subset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tautSystem_union_of_subset

#check @TopComb.Cech.orbitCylFixed_eq_preimage

/--
info: 'TopComb.Cech.orbitCylFixed_eq_preimage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylFixed_eq_preimage

#check @TopComb.Cech.exists_closed_nhdsSet_proj_preimage_subset

/--
info: 'TopComb.Cech.exists_closed_nhdsSet_proj_preimage_subset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_closed_nhdsSet_proj_preimage_subset

#check @TopComb.Cech.orbitCylOutside

/--
info: 'TopComb.Cech.orbitCylOutside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylOutside

#check @TopComb.Cech.preimage_orbitCylAug_union_eq

/--
info: 'TopComb.Cech.preimage_orbitCylAug_union_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_orbitCylAug_union_eq

#check @TopComb.Cech.isClosed_orbitMk_fixedPoints

/--
info: 'TopComb.Cech.isClosed_orbitMk_fixedPoints'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_orbitMk_fixedPoints

#check @TopComb.Cech.orbitCylTautSystem

/--
info: 'TopComb.Cech.orbitCylTautSystem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylTautSystem

#check @TopComb.Cech.orbitCylTautIso

/--
info: 'TopComb.Cech.orbitCylTautIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylTautIso

#check @TopComb.Cech.ι_orbitCylTautIso_hom

/--
info: 'TopComb.Cech.ι_orbitCylTautIso_hom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_orbitCylTautIso_hom

#check @TopComb.Cech.orbitCylExcisionEquiv

/--
info: 'TopComb.Cech.orbitCylExcisionEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylExcisionEquiv

#check @TopComb.Cech.orbitCylAugExcisionEquiv

/--
info: 'TopComb.Cech.orbitCylAugExcisionEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylAugExcisionEquiv

#check @TopComb.Cech.orbitCylAugExcisionEquiv_apply

/--
info: 'TopComb.Cech.orbitCylAugExcisionEquiv_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylAugExcisionEquiv_apply

#check @TopComb.Cech.TautSystem.ι_comapColimitIso_hom_assoc

/--
info: 'TopComb.Cech.TautSystem.ι_comapColimitIso_hom_assoc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TautSystem.ι_comapColimitIso_hom_assoc

#check @TopComb.MappingCylinder.cylMap

/--
info: 'TopComb.MappingCylinder.cylMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.cylMap

#check @TopComb.MappingCylinder.cylMap_mkCyl

/--
info: 'TopComb.MappingCylinder.cylMap_mkCyl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.cylMap_mkCyl

#check @TopComb.MappingCylinder.cylMap_mkBase

/--
info: 'TopComb.MappingCylinder.cylMap_mkBase'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.cylMap_mkBase

#check @TopComb.MappingCylinder.proj_cylMap

/--
info: 'TopComb.MappingCylinder.proj_cylMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.proj_cylMap

#check @TopComb.MappingCylinder.cylMap_cylMap

/--
info: 'TopComb.MappingCylinder.cylMap_cylMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.cylMap_cylMap

#check @TopComb.MappingCylinder.cylHomeomorph

/--
info: 'TopComb.MappingCylinder.cylHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.cylHomeomorph

#check @TopComb.MappingCylinder.cylHomeomorph_apply

/--
info: 'TopComb.MappingCylinder.cylHomeomorph_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.cylHomeomorph_apply

#check @TopComb.MappingCylinder.restrictCyl

/--
info: 'TopComb.MappingCylinder.restrictCyl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.restrictCyl

#check @TopComb.MappingCylinder.restrictCyl_mkCyl

/--
info: 'TopComb.MappingCylinder.restrictCyl_mkCyl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.restrictCyl_mkCyl

#check @TopComb.MappingCylinder.restrictCyl_mkBase

/--
info: 'TopComb.MappingCylinder.restrictCyl_mkBase'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.restrictCyl_mkBase

#check @TopComb.MappingCylinder.proj_restrictCyl

/--
info: 'TopComb.MappingCylinder.proj_restrictCyl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.proj_restrictCyl

#check @TopComb.MappingCylinder.injective_restrictCyl

/--
info: 'TopComb.MappingCylinder.injective_restrictCyl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.injective_restrictCyl

#check @TopComb.MappingCylinder.range_restrictCyl

/--
info: 'TopComb.MappingCylinder.range_restrictCyl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.range_restrictCyl

#check @TopComb.MappingCylinder.mkCyl_preimage_image_restrictCyl

/--
info: 'TopComb.MappingCylinder.mkCyl_preimage_image_restrictCyl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.mkCyl_preimage_image_restrictCyl

#check @TopComb.MappingCylinder.mkBase_preimage_image_restrictCyl

/--
info: 'TopComb.MappingCylinder.mkBase_preimage_image_restrictCyl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.mkBase_preimage_image_restrictCyl

#check @TopComb.MappingCylinder.isClosedEmbedding_restrictCyl

/--
info: 'TopComb.MappingCylinder.isClosedEmbedding_restrictCyl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.isClosedEmbedding_restrictCyl

#check @TopComb.MappingCylinder.restrictCylHomeomorph

/--
info: 'TopComb.MappingCylinder.restrictCylHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.restrictCylHomeomorph

#check @TopComb.MappingCylinder.coe_restrictCylHomeomorph

/--
info: 'TopComb.MappingCylinder.coe_restrictCylHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.coe_restrictCylHomeomorph

#check @TopComb.MappingCylinder.restrictCyl_preimage_range_incl

/--
info: 'TopComb.MappingCylinder.restrictCyl_preimage_range_incl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.restrictCyl_preimage_range_incl

#check @TopComb.MappingCylinder.restrictCyl_preimage_proj_preimage

/--
info: 'TopComb.MappingCylinder.restrictCyl_preimage_proj_preimage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.restrictCyl_preimage_proj_preimage

#check @TopComb.Cech.orbitMk_smul

/--
info: 'TopComb.Cech.orbitMk_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMk_smul

#check @TopComb.Cech.orbitPreimage

/--
info: 'TopComb.Cech.orbitPreimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitPreimage

#check @TopComb.Cech.mem_orbitPreimage

/--
info: 'TopComb.Cech.mem_orbitPreimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_orbitPreimage

#check @TopComb.Cech.orbitPreimageHomeomorph

/--
info: 'TopComb.Cech.orbitPreimageHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitPreimageHomeomorph

#check @TopComb.Cech.orbitPreimageQuotientMap

/--
info: 'TopComb.Cech.orbitPreimageQuotientMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitPreimageQuotientMap

#check @TopComb.Cech.orbitPreimageQuotientMap_mk

/--
info: 'TopComb.Cech.orbitPreimageQuotientMap_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitPreimageQuotientMap_mk

#check @TopComb.Cech.bijective_orbitPreimageQuotientMap

/--
info: 'TopComb.Cech.bijective_orbitPreimageQuotientMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_orbitPreimageQuotientMap

#check @TopComb.Cech.orbitPreimage_smul_eq_self

/--
info: 'TopComb.Cech.orbitPreimage_smul_eq_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitPreimage_smul_eq_self

#check @TopComb.Cech.orbitPreimageQuotientHomeomorph

/--
info: 'TopComb.Cech.orbitPreimageQuotientHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitPreimageQuotientHomeomorph

#check @TopComb.Cech.orbitPreimageQuotientHomeomorph_mk

/--
info: 'TopComb.Cech.orbitPreimageQuotientHomeomorph_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitPreimageQuotientHomeomorph_mk

#check @TopComb.Cech.orbitPreimage_square

/--
info: 'TopComb.Cech.orbitPreimage_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitPreimage_square

#check @TopComb.Cech.orbitCylRestrictHomeomorph

/--
info: 'TopComb.Cech.orbitCylRestrictHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylRestrictHomeomorph

#check @TopComb.Cech.coe_orbitCylRestrictHomeomorph_mkCyl

/--
info: 'TopComb.Cech.coe_orbitCylRestrictHomeomorph_mkCyl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_orbitCylRestrictHomeomorph_mkCyl

#check @TopComb.Cech.proj_orbitCylRestrictHomeomorph

/--
info: 'TopComb.Cech.proj_orbitCylRestrictHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.proj_orbitCylRestrictHomeomorph

#check @TopComb.Cech.preimage_orbitCylRestrictHomeomorph

/--
info: 'TopComb.Cech.preimage_orbitCylRestrictHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_orbitCylRestrictHomeomorph

#check @TopComb.Cech.orbitCylBottom_union_eq

/--
info: 'TopComb.Cech.orbitCylBottom_union_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylBottom_union_eq

#check @TopComb.Cech.orbitCylOutsideIso

/--
info: 'TopComb.Cech.orbitCylOutsideIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylOutsideIso

#check @TopComb.Cech.isClosedEmbedding_orbitMk_fixedPoints

/--
info: 'TopComb.Cech.isClosedEmbedding_orbitMk_fixedPoints'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedEmbedding_orbitMk_fixedPoints

#check @TopComb.Cech.range_orbitMk_fixedPoints

/--
info: 'TopComb.Cech.range_orbitMk_fixedPoints'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_orbitMk_fixedPoints

#check @TopComb.Cech.orbitFixedHomeomorph

/--
info: 'TopComb.Cech.orbitFixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitFixedHomeomorph

#check @TopComb.Cech.coe_orbitFixedHomeomorph

/--
info: 'TopComb.Cech.coe_orbitFixedHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_orbitFixedHomeomorph

#check @TopComb.Cech.isIso_cohomologyInMap_orbitMk_fixedPoints

/--
info: 'TopComb.Cech.isIso_cohomologyInMap_orbitMk_fixedPoints'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyInMap_orbitMk_fixedPoints

#check @TopComb.Cech.isIso_cohomologyInMap_proj_orbitCylFixed

/--
info: 'TopComb.Cech.isIso_cohomologyInMap_proj_orbitCylFixed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyInMap_proj_orbitCylFixed

#check @TopComb.Cech.orbitCylFixed_connecting

/--
info: 'TopComb.Cech.orbitCylFixed_connecting'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylFixed_connecting

#check @TopComb.Cech.orbitCylFixed_union_eq

/--
info: 'TopComb.Cech.orbitCylFixed_union_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylFixed_union_eq

#check @TopComb.Cech.orbitCylTautTransfer

/--
info: 'TopComb.Cech.orbitCylTautTransfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylTautTransfer

#check @TopComb.Cech.restrictMap_comp_orbitCylTautTransfer_hom

/--
info: 'TopComb.Cech.restrictMap_comp_orbitCylTautTransfer_hom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictMap_comp_orbitCylTautTransfer_hom

#check @TopComb.Cech.exists_pow_eq_one_of_isClosed_circle

/--
info: 'TopComb.Cech.exists_pow_eq_one_of_isClosed_circle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_pow_eq_one_of_isClosed_circle

#check @TopComb.Cech.circleRoots

/--
info: 'TopComb.Cech.circleRoots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleRoots

#check @TopComb.Cech.mem_circleRoots

/--
info: 'TopComb.Cech.mem_circleRoots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_circleRoots

#check @TopComb.Cech.finite_circleRoots

/--
info: 'TopComb.Cech.finite_circleRoots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finite_circleRoots

#check @TopComb.Cech.isCyclic_circleRoots

/--
info: 'TopComb.Cech.isCyclic_circleRoots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCyclic_circleRoots

#check @TopComb.Cech.exists_stabilizer_le_circleRoots

/--
info: 'TopComb.Cech.exists_stabilizer_le_circleRoots'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_stabilizer_le_circleRoots

#check @TopComb.Cech.smulCohomologyMap_eq_one_of_joined

/--
info: 'TopComb.Cech.smulCohomologyMap_eq_one_of_joined'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smulCohomologyMap_eq_one_of_joined

#check @TopComb.Cech.bijective_quotientProjCohomologyMap_of_smul_eq_one

/--
info: 'TopComb.Cech.bijective_quotientProjCohomologyMap_of_smul_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_quotientProjCohomologyMap_of_smul_eq_one

#check @TopComb.Cech.smulCohomologyMap_subgroup_eq_one

/--
info: 'TopComb.Cech.smulCohomologyMap_subgroup_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smulCohomologyMap_subgroup_eq_one

#check @TopComb.Cech.bijective_quotientProjCohomologyMap_subgroup

/--
info: 'TopComb.Cech.bijective_quotientProjCohomologyMap_subgroup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_quotientProjCohomologyMap_subgroup

#check @TopComb.Cech.orbitCylSMul_square

/--
info: 'TopComb.Cech.orbitCylSMul_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylSMul_square

#check @TopComb.Cech.orbitCylSMulMap

/--
info: 'TopComb.Cech.orbitCylSMulMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylSMulMap

#check @TopComb.Cech.orbitCyl_smul_mkCyl

/--
info: 'TopComb.Cech.orbitCyl_smul_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCyl_smul_mkCyl

#check @TopComb.Cech.orbitCyl_smul_mkBase

/--
info: 'TopComb.Cech.orbitCyl_smul_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCyl_smul_mkBase

#check @TopComb.Cech.orbitCyl_smul_incl

/--
info: 'TopComb.Cech.orbitCyl_smul_incl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCyl_smul_incl

#check @TopComb.Cech.proj_orbitCyl_smul

/--
info: 'TopComb.Cech.proj_orbitCyl_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.proj_orbitCyl_smul

#check @TopComb.Cech.smul_orbitCylAug_subset

/--
info: 'TopComb.Cech.smul_orbitCylAug_subset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_orbitCylAug_subset

#check @TopComb.Cech.smul_orbitCylOver_subset

/--
info: 'TopComb.Cech.smul_orbitCylOver_subset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_orbitCylOver_subset

#check @TopComb.Cech.smulCohomologyMap_orbitCyl_eq_one

/--
info: 'TopComb.Cech.smulCohomologyMap_orbitCyl_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smulCohomologyMap_orbitCyl_eq_one

#check @TopComb.Cech.bijective_quotientProjCohomologyMap_orbitCyl

/--
info: 'TopComb.Cech.bijective_quotientProjCohomologyMap_orbitCyl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_quotientProjCohomologyMap_orbitCyl

#check @TopComb.MappingCylinder.cylMap_preimage_range_incl

/--
info: 'TopComb.MappingCylinder.cylMap_preimage_range_incl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.cylMap_preimage_range_incl

#check @TopComb.MappingCylinder.cylMap_preimage_proj_preimage

/--
info: 'TopComb.MappingCylinder.cylMap_preimage_proj_preimage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.cylMap_preimage_proj_preimage

#check @TopComb.MappingCylinder.cylMap_preimage_bottom_union

/--
info: 'TopComb.MappingCylinder.cylMap_preimage_bottom_union'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.cylMap_preimage_bottom_union

#check @TopComb.Cech.subOrbitMap

/--
info: 'TopComb.Cech.subOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subOrbitMap

#check @TopComb.Cech.subOrbitMap_orbitMk

/--
info: 'TopComb.Cech.subOrbitMap_orbitMk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subOrbitMap_orbitMk

#check @TopComb.Cech.orbitCylToSub

/--
info: 'TopComb.Cech.orbitCylToSub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylToSub

#check @TopComb.Cech.orbitCylToSub_mkCyl

/--
info: 'TopComb.Cech.orbitCylToSub_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylToSub_mkCyl

#check @TopComb.Cech.orbitCylToSub_mkBase

/--
info: 'TopComb.Cech.orbitCylToSub_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylToSub_mkBase

#check @TopComb.Cech.orbitCylToSub_smul

/--
info: 'TopComb.Cech.orbitCylToSub_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylToSub_smul

#check @TopComb.Cech.orbitCylQuotToSub

/--
info: 'TopComb.Cech.orbitCylQuotToSub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylQuotToSub

#check @TopComb.Cech.orbitCylQuotToSub_mk

/--
info: 'TopComb.Cech.orbitCylQuotToSub_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylQuotToSub_mk

#check @TopComb.Cech.isQuotientMap_prodMap_orbitMk

/--
info: 'TopComb.Cech.isQuotientMap_prodMap_orbitMk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isQuotientMap_prodMap_orbitMk

#check @TopComb.Cech.factorsThrough_orbitCylQuot

/--
info: 'TopComb.Cech.factorsThrough_orbitCylQuot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.factorsThrough_orbitCylQuot

#check @TopComb.Cech.subCylToQuot

/--
info: 'TopComb.Cech.subCylToQuot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subCylToQuot

#check @TopComb.Cech.subCylToQuot_mk

/--
info: 'TopComb.Cech.subCylToQuot_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subCylToQuot_mk

#check @TopComb.Cech.subCylToQuot_one

/--
info: 'TopComb.Cech.subCylToQuot_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subCylToQuot_one

#check @TopComb.Cech.subToOrbitCylQuot

/--
info: 'TopComb.Cech.subToOrbitCylQuot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subToOrbitCylQuot

#check @TopComb.Cech.orbitCylQuotientHomeomorph

/--
info: 'TopComb.Cech.orbitCylQuotientHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylQuotientHomeomorph

#check @TopComb.Cech.orbitCylQuotientHomeomorph_mk

/--
info: 'TopComb.Cech.orbitCylQuotientHomeomorph_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylQuotientHomeomorph_mk

#check @TopComb.Cech.preimage_orbitCylQuotientHomeomorph

/--
info: 'TopComb.Cech.preimage_orbitCylQuotientHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_orbitCylQuotientHomeomorph

#check @TopComb.Cech.orbitCylAug_eq_bottom_union

/--
info: 'TopComb.Cech.orbitCylAug_eq_bottom_union'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylAug_eq_bottom_union

#check @TopComb.Cech.orbitMk_mul_smul

/--
info: 'TopComb.Cech.orbitMk_mul_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMk_mul_smul

#check @TopComb.Cech.quotientMulAction

/--
info: 'TopComb.Cech.quotientMulAction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientMulAction

#check @TopComb.Cech.quotient_smul_orbitMk

/--
info: 'TopComb.Cech.quotient_smul_orbitMk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotient_smul_orbitMk

#check @TopComb.Cech.subOrbitMap_smul

/--
info: 'TopComb.Cech.subOrbitMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subOrbitMap_smul

#check @TopComb.Cech.quotOrbitHomeomorph

/--
info: 'TopComb.Cech.quotOrbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotOrbitHomeomorph

#check @TopComb.Cech.quotOrbitHomeomorph_mk

/--
info: 'TopComb.Cech.quotOrbitHomeomorph_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotOrbitHomeomorph_mk

#check @TopComb.Cech.quotOrbitHomeomorph_symm_orbitMk

/--
info: 'TopComb.Cech.quotOrbitHomeomorph_symm_orbitMk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotOrbitHomeomorph_symm_orbitMk

#check @TopComb.Cech.eq_one_of_smul_orbitMk_eq

/--
info: 'TopComb.Cech.eq_one_of_smul_orbitMk_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_one_of_smul_orbitMk_eq

#check @TopComb.Cech.orbitMk_mem_fixedPoints_iff

/--
info: 'TopComb.Cech.orbitMk_mem_fixedPoints_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMk_mem_fixedPoints_iff

#check @TopComb.Cech.image_subOrbitMap_fixedPoints

/--
info: 'TopComb.Cech.image_subOrbitMap_fixedPoints'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.image_subOrbitMap_fixedPoints

#check @TopComb.Cech.subCyl_square

/--
info: 'TopComb.Cech.subCyl_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subCyl_square

#check @TopComb.Cech.subCylHomeomorph

/--
info: 'TopComb.Cech.subCylHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subCylHomeomorph

#check @TopComb.Cech.preimage_subCylHomeomorph

/--
info: 'TopComb.Cech.preimage_subCylHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_subCylHomeomorph

#check @TopComb.Cech.orbitCylQuotHomeomorph

/--
info: 'TopComb.Cech.orbitCylQuotHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylQuotHomeomorph

#check @TopComb.Cech.coe_orbitCylQuotHomeomorph

/--
info: 'TopComb.Cech.coe_orbitCylQuotHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_orbitCylQuotHomeomorph

#check @TopComb.Cech.preimage_orbitCylQuotHomeomorph

/--
info: 'TopComb.Cech.preimage_orbitCylQuotHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_orbitCylQuotHomeomorph

#check @TopComb.Cech.orbitCylQuotCohomologyMap

/--
info: 'TopComb.Cech.orbitCylQuotCohomologyMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylQuotCohomologyMap

#check @TopComb.Cech.bijective_orbitCylQuotCohomologyMap

/--
info: 'TopComb.Cech.bijective_orbitCylQuotCohomologyMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_orbitCylQuotCohomologyMap

#check @TopComb.Cech.surjective_powMonoidHom_circle

/--
info: 'TopComb.Cech.surjective_powMonoidHom_circle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_powMonoidHom_circle

#check @TopComb.Cech.circleRootsQuotientEquiv

/--
info: 'TopComb.Cech.circleRootsQuotientEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleRootsQuotientEquiv

#check @TopComb.Cech.circleRootsQuotientEquiv_mk

/--
info: 'TopComb.Cech.circleRootsQuotientEquiv_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleRootsQuotientEquiv_mk

#check @TopComb.Cech.circleRootsQuotientEquiv_symm_pow

/--
info: 'TopComb.Cech.circleRootsQuotientEquiv_symm_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleRootsQuotientEquiv_symm_pow

#check @TopComb.Cech.continuous_circleRootsQuotientEquiv

/--
info: 'TopComb.Cech.continuous_circleRootsQuotientEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_circleRootsQuotientEquiv

#check @TopComb.Cech.circleRootsQuotientHomeomorph

/--
info: 'TopComb.Cech.circleRootsQuotientHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleRootsQuotientHomeomorph

#check @TopComb.Cech.coe_circleRootsQuotientHomeomorph_symm

/--
info: 'TopComb.Cech.coe_circleRootsQuotientHomeomorph_symm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_circleRootsQuotientHomeomorph_symm

#check @TopComb.Cech.RootsQuot

/--
info: 'TopComb.Cech.RootsQuot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RootsQuot

#check @TopComb.Cech.rootsMk

/--
info: 'TopComb.Cech.rootsMk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsMk

#check @TopComb.Cech.smul_rootsMk

/--
info: 'TopComb.Cech.smul_rootsMk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_rootsMk

#check @TopComb.Cech.pow_smul_rootsMk

/--
info: 'TopComb.Cech.pow_smul_rootsMk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pow_smul_rootsMk

#check @TopComb.Cech.fixedPoints_rootsQuot

/--
info: 'TopComb.Cech.fixedPoints_rootsQuot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPoints_rootsQuot

#check @TopComb.Cech.rootsMk_mem_fixedPoints_iff

/--
info: 'TopComb.Cech.rootsMk_mem_fixedPoints_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsMk_mem_fixedPoints_iff

#check @TopComb.Cech.rootsQuot_semifree

/--
info: 'TopComb.Cech.rootsQuot_semifree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsQuot_semifree

#check @TopComb.Cech.rootsQuotOrbitHomeomorph

/--
info: 'TopComb.Cech.rootsQuotOrbitHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsQuotOrbitHomeomorph

#check @TopComb.Cech.rootsQuotOrbitHomeomorph_symm_orbitMk

/--
info: 'TopComb.Cech.rootsQuotOrbitHomeomorph_symm_orbitMk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsQuotOrbitHomeomorph_symm_orbitMk

#check @TopComb.Cech.rootsOrbitHomeomorph

/--
info: 'TopComb.Cech.rootsOrbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsOrbitHomeomorph

#check @TopComb.Cech.rootsCyl_square

/--
info: 'TopComb.Cech.rootsCyl_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsCyl_square

#check @TopComb.Cech.rootsCylHomeomorph

/--
info: 'TopComb.Cech.rootsCylHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsCylHomeomorph

#check @TopComb.Cech.preimage_rootsCylHomeomorph

/--
info: 'TopComb.Cech.preimage_rootsCylHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_rootsCylHomeomorph

#check @TopComb.Cech.orbitCylRootsHomeomorph

/--
info: 'TopComb.Cech.orbitCylRootsHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylRootsHomeomorph

#check @TopComb.Cech.coe_orbitCylRootsHomeomorph

/--
info: 'TopComb.Cech.coe_orbitCylRootsHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_orbitCylRootsHomeomorph

#check @TopComb.Cech.preimage_orbitCylRootsHomeomorph

/--
info: 'TopComb.Cech.preimage_orbitCylRootsHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_orbitCylRootsHomeomorph

#check @TopComb.Cech.rootsCylCohomologyMap

/--
info: 'TopComb.Cech.rootsCylCohomologyMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsCylCohomologyMap

#check @TopComb.Cech.bijective_rootsCylCohomologyMap

/--
info: 'TopComb.Cech.bijective_rootsCylCohomologyMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_rootsCylCohomologyMap

#check @TopComb.Cech.bijective_cohomologyMap_of_comp

/--
info: 'TopComb.Cech.bijective_cohomologyMap_of_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_of_comp

#check @TopComb.Cech.bijective_cohomologyMap_homeomorph

/--
info: 'TopComb.Cech.bijective_cohomologyMap_homeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_homeomorph

#check @TopComb.Cech.injective_of_bijective_comp

/--
info: 'TopComb.Cech.injective_of_bijective_comp' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_of_bijective_comp

#check @TopComb.Cech.Finitistic.of_homeomorph

/--
info: 'TopComb.Cech.Finitistic.of_homeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Finitistic.of_homeomorph

#check @TopComb.Cech.outsidePart

/--
info: 'TopComb.Cech.outsidePart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.outsidePart

#check @TopComb.Cech.outsideBase

/--
info: 'TopComb.Cech.outsideBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.outsideBase

#check @TopComb.Cech.outsideBase_mk

/--
info: 'TopComb.Cech.outsideBase_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.outsideBase_mk

#check @TopComb.Cech.outsideCyl

/--
info: 'TopComb.Cech.outsideCyl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.outsideCyl

#check @TopComb.Cech.outsideCyl_mkCyl

/--
info: 'TopComb.Cech.outsideCyl_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.outsideCyl_mkCyl

#check @TopComb.Cech.proj_outsideCyl

/--
info: 'TopComb.Cech.proj_outsideCyl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.proj_outsideCyl

#check @TopComb.Cech.preimage_outsideCyl

/--
info: 'TopComb.Cech.preimage_outsideCyl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_outsideCyl

#check @TopComb.Cech.coe_orbitPreimageQuotientHomeomorph_outside

/--
info: 'TopComb.Cech.coe_orbitPreimageQuotientHomeomorph_outside'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_orbitPreimageQuotientHomeomorph_outside

#check @TopComb.Cech.coe_orbitCylRestrictHomeomorph_outside

/--
info: 'TopComb.Cech.coe_orbitCylRestrictHomeomorph_outside'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_orbitCylRestrictHomeomorph_outside

#check @TopComb.Cech.union_interior_compl_eq_univ

/--
info: 'TopComb.Cech.union_interior_compl_eq_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.union_interior_compl_eq_univ

#check @TopComb.Cech.bijective_outsideBase

/--
info: 'TopComb.Cech.bijective_outsideBase'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_outsideBase

#check @TopComb.Cech.bijective_outsideCyl

/--
info: 'TopComb.Cech.bijective_outsideCyl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_outsideCyl

#check @TopComb.Cech.circleCylProj_cylMap

/--
info: 'TopComb.Cech.circleCylProj_cylMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleCylProj_cylMap

#check @TopComb.Cech.cylOver_subset_preimage_cylMap

/--
info: 'TopComb.Cech.cylOver_subset_preimage_cylMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cylOver_subset_preimage_cylMap

#check @TopComb.Cech.thomSet_subset_preimage_cylMap

/--
info: 'TopComb.Cech.thomSet_subset_preimage_cylMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.thomSet_subset_preimage_cylMap

#check @TopComb.Cech.cohomologyMap_cylMap_thomMap

/--
info: 'TopComb.Cech.cohomologyMap_cylMap_thomMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_cylMap_thomMap

#check @TopComb.Cech.cohomologyMap_restrictMap_apply

/--
info: 'TopComb.Cech.cohomologyMap_restrictMap_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_restrictMap_apply

#check @TopComb.Cech.restrictMap_cohomologyMap_apply

/--
info: 'TopComb.Cech.restrictMap_cohomologyMap_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictMap_cohomologyMap_apply

#check @TopComb.Cech.outsidePart_free

/--
info: 'TopComb.Cech.outsidePart_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.outsidePart_free

#check @TopComb.Cech.finitistic_outsidePart

/--
info: 'TopComb.Cech.finitistic_outsidePart'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finitistic_outsidePart

#check @TopComb.Cech.orbitCylAug_union_eq

/--
info: 'TopComb.Cech.orbitCylAug_union_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylAug_union_eq

#check @TopComb.Cech.preimage_outsideCyl_orbitCylAug

/--
info: 'TopComb.Cech.preimage_outsideCyl_orbitCylAug'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_outsideCyl_orbitCylAug

#check @TopComb.Cech.isClosed_orbitCylAug_union

/--
info: 'TopComb.Cech.isClosed_orbitCylAug_union'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_orbitCylAug_union

#check @TopComb.Cech.isClosed_orbitMk_image_union

/--
info: 'TopComb.Cech.isClosed_orbitMk_image_union'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_orbitMk_image_union

#check @TopComb.Cech.bijective_outsideCyl_orbitCylAug

/--
info: 'TopComb.Cech.bijective_outsideCyl_orbitCylAug'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_outsideCyl_orbitCylAug

#check @TopComb.Cech.semifreeEquiv

/--
info: 'TopComb.Cech.semifreeEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.semifreeEquiv

#check @TopComb.Cech.semifreeEquiv_spec

/--
info: 'TopComb.Cech.semifreeEquiv_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.semifreeEquiv_spec

#check @TopComb.Cech.outsideIncl

/--
info: 'TopComb.Cech.outsideIncl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.outsideIncl

#check @TopComb.Cech.continuous_outsideIncl

/--
info: 'TopComb.Cech.continuous_outsideIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_outsideIncl

#check @TopComb.Cech.outsideIncl_smul

/--
info: 'TopComb.Cech.outsideIncl_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.outsideIncl_smul

#check @TopComb.Cech.outsideCyl_cylMap_outsideIncl

/--
info: 'TopComb.Cech.outsideCyl_cylMap_outsideIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.outsideCyl_cylMap_outsideIncl

#check @TopComb.Cech.outsideBase_circleQuotientMap_outsideIncl

/--
info: 'TopComb.Cech.outsideBase_circleQuotientMap_outsideIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.outsideBase_circleQuotientMap_outsideIncl

#check @TopComb.Cech.interior_subset_of_subset_interior

/--
info: 'TopComb.Cech.interior_subset_of_subset_interior'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.interior_subset_of_subset_interior

#check @TopComb.Cech.cohomologyMap_cylMap_outsideIncl_apply

/--
info: 'TopComb.Cech.cohomologyMap_cylMap_outsideIncl_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_cylMap_outsideIncl_apply

#check @TopComb.Cech.restrictMap_semifreeEquiv

/--
info: 'TopComb.Cech.restrictMap_semifreeEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictMap_semifreeEquiv

#check @TopComb.Cech.isClosedMap_orbitMk_circle

/--
info: 'TopComb.Cech.isClosedMap_orbitMk_circle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedMap_orbitMk_circle

#check @TopComb.Cech.orbitCylFixed_subset_orbitCylAug_union

/--
info: 'TopComb.Cech.orbitCylFixed_subset_orbitCylAug_union'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylFixed_subset_orbitCylAug_union

#check @TopComb.Cech.subset_interior_closedNbhd

/--
info: 'TopComb.Cech.subset_interior_closedNbhd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subset_interior_closedNbhd

#check @TopComb.Cech.semifreeDiagramIso

/--
info: 'TopComb.Cech.semifreeDiagramIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.semifreeDiagramIso

#check @TopComb.Cech.semifreeThomIso

/--
info: 'TopComb.Cech.semifreeThomIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.semifreeThomIso

#check @TopComb.Cech.semifreeThomIso_inv_restrictMap

/--
info: 'TopComb.Cech.semifreeThomIso_inv_restrictMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.semifreeThomIso_inv_restrictMap

#check @TopComb.Cech.orbitCylOver_subset_orbitCylFixed_union

/--
info: 'TopComb.Cech.orbitCylOver_subset_orbitCylFixed_union'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylOver_subset_orbitCylFixed_union

#check @TopComb.Cech.orbitCylFixed_union_subset_orbitCylAug_union

/--
info: 'TopComb.Cech.orbitCylFixed_union_subset_orbitCylAug_union'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylFixed_union_subset_orbitCylAug_union

#check @TopComb.Cech.orbitCylFixed_union_eq_preimage

/--
info: 'TopComb.Cech.orbitCylFixed_union_eq_preimage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylFixed_union_eq_preimage

#check @TopComb.Cech.univ_subset_incl_preimage_orbitCylAug_union

/--
info: 'TopComb.Cech.univ_subset_incl_preimage_orbitCylAug_union'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.univ_subset_incl_preimage_orbitCylAug_union

#check @TopComb.Cech.subset_incl_preimage_orbitCylOver

/--
info: 'TopComb.Cech.subset_incl_preimage_orbitCylOver'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subset_incl_preimage_orbitCylOver

#check @TopComb.Cech.continuous_incl_fixedPoints

/--
info: 'TopComb.Cech.continuous_incl_fixedPoints'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_incl_fixedPoints

#check @TopComb.Cech.univ_subset_incl_preimage_orbitCylFixed_union

/--
info: 'TopComb.Cech.univ_subset_incl_preimage_orbitCylFixed_union'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.univ_subset_incl_preimage_orbitCylFixed_union

#check @TopComb.Cech.univ_subset_incl_preimage_orbitCylAug_union'

/--
info: 'TopComb.Cech.univ_subset_incl_preimage_orbitCylAug_union''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.univ_subset_incl_preimage_orbitCylAug_union'

#check @TopComb.Cech.subset_incl_preimage_orbitCylOver'

/--
info: 'TopComb.Cech.subset_incl_preimage_orbitCylOver''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subset_incl_preimage_orbitCylOver'

#check @TopComb.Cech.subset_orbitMk_preimage_union

/--
info: 'TopComb.Cech.subset_orbitMk_preimage_union'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subset_orbitMk_preimage_union

#check @TopComb.Cech.bijective_cohomologyMap_proj_of_eq

/--
info: 'TopComb.Cech.bijective_cohomologyMap_proj_of_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_proj_of_eq

#check @TopComb.Cech.smithGysinBaseEquiv

/--
info: 'TopComb.Cech.smithGysinBaseEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinBaseEquiv

#check @TopComb.Cech.smithGysinBaseEquiv_apply

/--
info: 'TopComb.Cech.smithGysinBaseEquiv_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinBaseEquiv_apply

#check @TopComb.Cech.bijective_smithGysinAug

/--
info: 'TopComb.Cech.bijective_smithGysinAug'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_smithGysinAug

#check @TopComb.Cech.smithGysinAugEquiv

/--
info: 'TopComb.Cech.smithGysinAugEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinAugEquiv

#check @TopComb.Cech.cohomologyToIn_smithGysinAugEquiv

/--
info: 'TopComb.Cech.cohomologyToIn_smithGysinAugEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyToIn_smithGysinAugEquiv

#check @TopComb.Cech.bijective_smithGysinFixed

/--
info: 'TopComb.Cech.bijective_smithGysinFixed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_smithGysinFixed

#check @TopComb.Cech.smithGysinFixedEquiv

/--
info: 'TopComb.Cech.smithGysinFixedEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinFixedEquiv

#check @TopComb.Cech.cohomologyToIn_smithGysinFixedEquiv

/--
info: 'TopComb.Cech.cohomologyToIn_smithGysinFixedEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyToIn_smithGysinFixedEquiv

#check @TopComb.Cech.smithGysinPullback

/--
info: 'TopComb.Cech.smithGysinPullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinPullback

#check @TopComb.Cech.smithGysinRestrict

/--
info: 'TopComb.Cech.smithGysinRestrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinRestrict

#check @TopComb.Cech.smithGysinBoundary

/--
info: 'TopComb.Cech.smithGysinBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinBoundary

#check @TopComb.Cech.smithGysinEuler

/--
info: 'TopComb.Cech.smithGysinEuler' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinEuler

#check @TopComb.Cech.smithGysinFixedConnecting

/--
info: 'TopComb.Cech.smithGysinFixedConnecting'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinFixedConnecting

#check @TopComb.Cech.smithGysinMap₂

/--
info: 'TopComb.Cech.smithGysinMap₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinMap₂

#check @TopComb.Cech.smithGysinMap₃

/--
info: 'TopComb.Cech.smithGysinMap₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinMap₃

#check @TopComb.Cech.smithGysinPullback_baseEquiv_symm

/--
info: 'TopComb.Cech.smithGysinPullback_baseEquiv_symm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinPullback_baseEquiv_symm

#check @TopComb.Cech.smithGysinRestrict_augEquiv

/--
info: 'TopComb.Cech.smithGysinRestrict_augEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinRestrict_augEquiv

#check @TopComb.Cech.smithGysinMap₂_augEquiv

/--
info: 'TopComb.Cech.smithGysinMap₂_augEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinMap₂_augEquiv

#check @TopComb.Cech.smithGysinMap₃_prodCongr

/--
info: 'TopComb.Cech.smithGysinMap₃_prodCongr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinMap₃_prodCongr

#check @TopComb.Cech.exact_smithGysin₁

/--
info: 'TopComb.Cech.exact_smithGysin₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_smithGysin₁

#check @TopComb.Cech.exact_smithGysin₂

/--
info: 'TopComb.Cech.exact_smithGysin₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_smithGysin₂

#check @TopComb.Cech.exact_smithGysin₃

/--
info: 'TopComb.Cech.exact_smithGysin₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_smithGysin₃

#check @TopComb.Cech.smithGysinBaseEquiv_smithGysinEuler

/--
info: 'TopComb.Cech.smithGysinBaseEquiv_smithGysinEuler'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinBaseEquiv_smithGysinEuler

#check @TopComb.Cech.smithGysinEuler_restrictMap

/--
info: 'TopComb.Cech.smithGysinEuler_restrictMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinEuler_restrictMap

#check @TopComb.Cech.exact_of_exact_prod

/--
info: 'TopComb.Cech.exact_of_exact_prod' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_of_exact_prod

#check @TopComb.Cech.exact_of_exact_prod_coprod

/--
info: 'TopComb.Cech.exact_of_exact_prod_coprod' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_of_exact_prod_coprod

#check @TopComb.Cech.exact_of_exact_coprod

/--
info: 'TopComb.Cech.exact_of_exact_coprod' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_of_exact_coprod

#check @TopComb.Cech.subsingleton_cohomology_orbitCylAug_union

/--
info: 'TopComb.Cech.subsingleton_cohomology_orbitCylAug_union'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_orbitCylAug_union

#check @TopComb.Cech.injective_smithGysinPullback_zero

/--
info: 'TopComb.Cech.injective_smithGysinPullback_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_smithGysinPullback_zero

#check @TopComb.Cech.exact_smithGysinPullback_restrict_zero

/--
info: 'TopComb.Cech.exact_smithGysinPullback_restrict_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_smithGysinPullback_restrict_zero

#check @TopComb.Cech.exact_smithGysinRestrict_fixedConnecting_zero

/--
info: 'TopComb.Cech.exact_smithGysinRestrict_fixedConnecting_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_smithGysinRestrict_fixedConnecting_zero

#check @TopComb.Cech.exact_smithGysinFixedConnecting_pullback_zero

/--
info: 'TopComb.Cech.exact_smithGysinFixedConnecting_pullback_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_smithGysinFixedConnecting_pullback_zero

#check @TopComb.Cech.smul_empty_subset

/--
info: 'TopComb.Cech.smul_empty_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_empty_subset

#check @TopComb.Cech.t2Space_rootsQuot

/--
info: 'TopComb.Cech.t2Space_rootsQuot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.t2Space_rootsQuot

#check @TopComb.Cech.paracompactSpace_rootsQuot

/--
info: 'TopComb.Cech.paracompactSpace_rootsQuot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.paracompactSpace_rootsQuot

#check @TopComb.Cech.t2Space_rootsQuot_orbit

/--
info: 'TopComb.Cech.t2Space_rootsQuot_orbit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.t2Space_rootsQuot_orbit

#check @TopComb.Cech.paracompactSpace_rootsQuot_orbit

/--
info: 'TopComb.Cech.paracompactSpace_rootsQuot_orbit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.paracompactSpace_rootsQuot_orbit

#check @TopComb.Cech.finitistic_rootsQuot_orbit

/--
info: 'TopComb.Cech.finitistic_rootsQuot_orbit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finitistic_rootsQuot_orbit

#check @TopComb.Cech.preimage_rootsQuotOrbitHomeomorph

/--
info: 'TopComb.Cech.preimage_rootsQuotOrbitHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_rootsQuotOrbitHomeomorph

#check @TopComb.Cech.orbitCylAug_union_empty

/--
info: 'TopComb.Cech.orbitCylAug_union_empty'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCylAug_union_empty

#check @TopComb.Cech.rootsAugIso

/--
info: 'TopComb.Cech.rootsAugIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rootsAugIso

#check @TopComb.Cech.rationalThomIso

/--
info: 'TopComb.Cech.rationalThomIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rationalThomIso

#check @TopComb.Cech.subsingleton_cohomology_orbitCylAug_rational

/--
info: 'TopComb.Cech.subsingleton_cohomology_orbitCylAug_rational'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_orbitCylAug_rational
