module

import TopComb.Mackey.RelativeThom.CupRestriction
import TopComb.Mackey.RelativeThom.TripleSequence
import TopComb.Mackey.RelativeThom.OpenDouble
import TopComb.Mackey.RelativeThom.OpenThom
import TopComb.Mackey.RelativeThom.ProductThom
import TopComb.Mackey.RelativeThom.Collar
import TopComb.Mackey.RelativeThom.OrbitRelativeThom
import TopComb.Mackey.RelativeThom.PairThom
import TopComb.Mackey.RelativeThom.OrbitTriple
import TopComb.Mackey.RelativeThom.PairGysin

#check @TopCat.toSmallSecond
/--
info: 'TopCat.toSmallSecond' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopCat.toSmallSecond

#check @TopCat.toSmallSecond_right
/--
info: 'TopCat.toSmallSecond_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopCat.toSmallSecond_right

#check @TopCat.toSmallSecond_comp
/--
info: 'TopCat.toSmallSecond_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopCat.toSmallSecond_comp

#check @TopCat.toSmallSecond_diagonal
/--
info: 'TopCat.toSmallSecond_diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopCat.toSmallSecond_diagonal

#check @TopCat.restrict_singularRelativeCup
/--
info: 'TopCat.restrict_singularRelativeCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopCat.restrict_singularRelativeCup

#check @TopPair.tripleRestrict
/--
info: 'TopPair.tripleRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.tripleRestrict

#check @TopPair.excisionRestrict
/--
info: 'TopPair.excisionRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.excisionRestrict

#check @TopPair.innerIso
/--
info: 'TopPair.innerIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.innerIso

#check @TopPair.tripleConnecting
/--
info: 'TopPair.tripleConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.tripleConnecting

#check @TopPair.innerIso_inv_comp
/--
info: 'TopPair.innerIso_inv_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.innerIso_inv_comp

#check @TopPair.innerIso_inv_comp_apply
/--
info: 'TopPair.innerIso_inv_comp_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.innerIso_inv_comp_apply

#check @TopPair.tripleRestrict_apply
/--
info: 'TopPair.tripleRestrict_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.tripleRestrict_apply

#check @TopPair.bijective_map_iso
/--
info: 'TopPair.bijective_map_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.bijective_map_iso

#check @TopPair.exact_tripleRestrict_excisionRestrict
/--
info: 'TopPair.exact_tripleRestrict_excisionRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.exact_tripleRestrict_excisionRestrict

#check @TopPair.exact_excisionRestrict_connecting
/--
info: 'TopPair.exact_excisionRestrict_connecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.exact_excisionRestrict_connecting

#check @TopPair.exact_connecting_tripleRestrict
/--
info: 'TopPair.exact_connecting_tripleRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.exact_connecting_tripleRestrict

#check @TopPair.injective_homologyMap_zero
/--
info: 'TopPair.injective_homologyMap_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.injective_homologyMap_zero

#check @TopPair.injective_tripleRestrict
/--
info: 'TopPair.injective_tripleRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.injective_tripleRestrict

#check @TopPair.bijective_ofSubsetMap
/--
info: 'TopPair.bijective_ofSubsetMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.bijective_ofSubsetMap

#check @TopComb.OpenDouble.Space
/--
info: 'TopComb.OpenDouble.Space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenDouble.Space

#check @TopComb.OpenDouble.continuous_val
/--
info: 'TopComb.OpenDouble.continuous_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenDouble.continuous_val

#check @TopComb.OpenDouble.fold
/--
info: 'TopComb.OpenDouble.fold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenDouble.fold

#check @TopComb.OpenDouble.bottom
/--
info: 'TopComb.OpenDouble.bottom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenDouble.bottom

#check @TopComb.OpenDouble.top
/--
info: 'TopComb.OpenDouble.top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenDouble.top

#check @TopComb.OpenDouble.lower
/--
info: 'TopComb.OpenDouble.lower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenDouble.lower

#check @TopComb.OpenDouble.floor
/--
info: 'TopComb.OpenDouble.floor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenDouble.floor

#check @TopComb.OpenDouble.isClosed_floor
/--
info: 'TopComb.OpenDouble.isClosed_floor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenDouble.isClosed_floor

#check @TopComb.OpenDouble.isOpen_lower
/--
info: 'TopComb.OpenDouble.isOpen_lower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenDouble.isOpen_lower

#check @TopComb.OpenDouble.over
/--
info: 'TopComb.OpenDouble.over' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenDouble.over

#check @TopComb.OpenDouble.isOpen_over
/--
info: 'TopComb.OpenDouble.isOpen_over' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenDouble.isOpen_over

#check @TopComb.OpenDouble.mapsTo_top
/--
info: 'TopComb.OpenDouble.mapsTo_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenDouble.mapsTo_top

#check @TopComb.OpenDouble.mapsTo_bottom
/--
info: 'TopComb.OpenDouble.mapsTo_bottom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenDouble.mapsTo_bottom

#check @TopComb.OpenDouble.bijective_top
/--
info: 'TopComb.OpenDouble.bijective_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenDouble.bijective_top

#check @TopComb.OpenDouble.exists_bottom_factorization
/--
info: 'TopComb.OpenDouble.exists_bottom_factorization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenDouble.exists_bottom_factorization

#check @TopComb.OpenDouble.surjective_excisionRestrict
/--
info: 'TopComb.OpenDouble.surjective_excisionRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenDouble.surjective_excisionRestrict

#check @TopComb.OpenDouble.injective_restrict
/--
info: 'TopComb.OpenDouble.injective_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenDouble.injective_restrict

#check @TopComb.OpenDouble.exact_restrict_bottom
/--
info: 'TopComb.OpenDouble.exact_restrict_bottom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenDouble.exact_restrict_bottom

#check @TopPair.relativeThom
/--
info: 'TopPair.relativeThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.relativeThom

#check @TopPair.relativeThom_apply
/--
info: 'TopPair.relativeThom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.relativeThom_apply

#check @TopPair.relativeThom_naturality
/--
info: 'TopPair.relativeThom_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.relativeThom_naturality

#check @TopPair.tripleRestrict_relativeThom
/--
info: 'TopPair.tripleRestrict_relativeThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.tripleRestrict_relativeThom

#check @TopPair.bijective_π_of_isEmpty
/--
info: 'TopPair.bijective_π_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.bijective_π_of_isEmpty

#check @TopPair.π_tripleRestrict
/--
info: 'TopPair.π_tripleRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.π_tripleRestrict

#check @TopPair.bijective_top_empty
/--
info: 'TopPair.bijective_top_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.bijective_top_empty

#check @TopPair.injective_exact_empty
/--
info: 'TopPair.injective_exact_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.injective_exact_empty

#check @TopPair.doubleMap
/--
info: 'TopPair.doubleMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.doubleMap

#check @TopPair.doubleClass
/--
info: 'TopPair.doubleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.doubleClass

#check @TopPair.bijective_relativeThom
/--
info: 'TopPair.bijective_relativeThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.bijective_relativeThom

#check @TopComb.offZero
/--
info: 'TopComb.offZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.offZero

#check @TopComb.prodFibreClass
/--
info: 'TopComb.prodFibreClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodFibreClass

#check @TopComb.prodFibreClass_map
/--
info: 'TopComb.prodFibreClass_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodFibreClass_map

#check @TopComb.bijective_pullbackCup_prodFibreClass
/--
info: 'TopComb.bijective_pullbackCup_prodFibreClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pullbackCup_prodFibreClass

#check @TopComb.doubleProdHomeo
/--
info: 'TopComb.doubleProdHomeo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.doubleProdHomeo

#check @TopComb.bijective_relativeThom_prod
/--
info: 'TopComb.bijective_relativeThom_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_relativeThom_prod

#check @TopComb.GSpacePair.GHomotopic.absSub
/--
info: 'TopComb.GSpacePair.GHomotopic.absSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.GHomotopic.absSub

#check @TopComb.GSpacePair.GHomotopic.absSpace
/--
info: 'TopComb.GSpacePair.GHomotopic.absSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.GHomotopic.absSpace

#check @TopComb.GSpacePair.relThomPair
/--
info: 'TopComb.GSpacePair.relThomPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.relThomPair

#check @TopComb.GSpacePair.relThomPairMap
/--
info: 'TopComb.GSpacePair.relThomPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.relThomPairMap

#check @TopComb.GSpacePair.relThomPairMap_comp
/--
info: 'TopComb.GSpacePair.relThomPairMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.relThomPairMap_comp

#check @TopComb.GSpacePair.relThomPairMap_id
/--
info: 'TopComb.GSpacePair.relThomPairMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.relThomPairMap_id

#check @TopComb.GSpacePair.GHomotopic.relThomPairMap
/--
info: 'TopComb.GSpacePair.GHomotopic.relThomPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.GHomotopic.relThomPairMap

#check @TopComb.GSpacePair.collarAction
/--
info: 'TopComb.GSpacePair.collarAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.collarAction

#check @TopComb.GSpacePair.collar
/--
info: 'TopComb.GSpacePair.collar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.collar

#check @TopComb.GSpacePair.continuous_collar_val
/--
info: 'TopComb.GSpacePair.continuous_collar_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.continuous_collar_val

#check @TopComb.GSpacePair.isOpen_collar_sub
/--
info: 'TopComb.GSpacePair.isOpen_collar_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.isOpen_collar_sub

#check @TopComb.GSpacePair.collarProj
/--
info: 'TopComb.GSpacePair.collarProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.collarProj

#check @TopComb.GSpacePair.CollarRetraction
/--
info: 'TopComb.GSpacePair.CollarRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.CollarRetraction

#check @TopComb.GSpacePair.CollarRetraction.apply_collar
/--
info: 'TopComb.GSpacePair.CollarRetraction.apply_collar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.CollarRetraction.apply_collar

#check @TopComb.GSpacePair.CollarRetraction.section'
/--
info: 'TopComb.GSpacePair.CollarRetraction.section'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.CollarRetraction.section'

#check @TopComb.GSpacePair.CollarRetraction.nhd
/--
info: 'TopComb.GSpacePair.CollarRetraction.nhd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.CollarRetraction.nhd

#check @TopComb.GSpacePair.CollarRetraction.isOpen_nhd
/--
info: 'TopComb.GSpacePair.CollarRetraction.isOpen_nhd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.CollarRetraction.isOpen_nhd

#check @TopComb.GSpacePair.CollarRetraction.smul_mem_nhd
/--
info: 'TopComb.GSpacePair.CollarRetraction.smul_mem_nhd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.CollarRetraction.smul_mem_nhd

#check @TopComb.GSpacePair.CollarRetraction.subset_nhd
/--
info: 'TopComb.GSpacePair.CollarRetraction.subset_nhd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.CollarRetraction.subset_nhd

#check @TopComb.GSpacePair.CollarRetraction.collarProj_section
/--
info: 'TopComb.GSpacePair.CollarRetraction.collarProj_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.CollarRetraction.collarProj_section

#check @TopComb.GSpacePair.CollarRetraction.section_collarProj
/--
info: 'TopComb.GSpacePair.CollarRetraction.section_collarProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.CollarRetraction.section_collarProj

#check @TopComb.GSpacePair.nonempty_collarRetraction
/--
info: 'TopComb.GSpacePair.nonempty_collarRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.nonempty_collarRetraction

#check @TopComb.continuous_subtypeInterProd
/--
info: 'TopComb.continuous_subtypeInterProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_subtypeInterProd

#check @TopComb.ExcisiveClass.relThomPair
/--
info: 'TopComb.ExcisiveClass.relThomPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExcisiveClass.relThomPair

#check @TopComb.ExcisiveClass.collarThom
/--
info: 'TopComb.ExcisiveClass.collarThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExcisiveClass.collarThom

#check @TopComb.GSpacePair.orbitImage
/--
info: 'TopComb.GSpacePair.orbitImage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.orbitImage

#check @TopComb.GSpacePair.mk_mem_orbitImage
/--
info: 'TopComb.GSpacePair.mk_mem_orbitImage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.mk_mem_orbitImage

#check @TopComb.GSpacePair.isOpen_orbitImage
/--
info: 'TopComb.GSpacePair.isOpen_orbitImage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.isOpen_orbitImage

#check @TopComb.GSpacePair.mapsTo_orbitImage
/--
info: 'TopComb.GSpacePair.mapsTo_orbitImage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.mapsTo_orbitImage

#check @TopComb.GSpacePair.orbitPairIso
/--
info: 'TopComb.GSpacePair.orbitPairIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.orbitPairIso

#check @TopComb.GSpacePair.fst_orbitPairIso_hom
/--
info: 'TopComb.GSpacePair.fst_orbitPairIso_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.fst_orbitPairIso_hom

#check @TopComb.GSpacePair.fst_orbitPairIso_inv
/--
info: 'TopComb.GSpacePair.fst_orbitPairIso_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.fst_orbitPairIso_inv

#check @TopComb.GSpacePair.mem_orbitImage_relThomPair
/--
info: 'TopComb.GSpacePair.mem_orbitImage_relThomPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.mem_orbitImage_relThomPair

#check @TopComb.GSpacePair.relOrbitPairIso
/--
info: 'TopComb.GSpacePair.relOrbitPairIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.relOrbitPairIso

#check @TopComb.GSpacePair.fst_relOrbitPairIso_hom
/--
info: 'TopComb.GSpacePair.fst_relOrbitPairIso_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.fst_relOrbitPairIso_hom

#check @TopComb.isOpen_thomPair_sub
/--
info: 'TopComb.isOpen_thomPair_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_thomPair_sub

#check @TopComb.orbitThomClass'
/--
info: 'TopComb.orbitThomClass'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitThomClass'

#check @TopComb.orbitRelThom
/--
info: 'TopComb.orbitRelThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitRelThom

#check @TopComb.orbitRelThom_apply
/--
info: 'TopComb.orbitRelThom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitRelThom_apply

#check @TopComb.orbitRelThom_naturality
/--
info: 'TopComb.orbitRelThom_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitRelThom_naturality

#check @TopComb.isOpen_offZero
/--
info: 'TopComb.isOpen_offZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_offZero

#check @TopComb.spaceRelThom
/--
info: 'TopComb.spaceRelThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spaceRelThom

#check @TopComb.toOrbitPair_orbitRelThom
/--
info: 'TopComb.toOrbitPair_orbitRelThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toOrbitPair_orbitRelThom

#check @TopComb.translation_spaceRelThom
/--
info: 'TopComb.translation_spaceRelThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.translation_spaceRelThom

#check @TopComb.bijective_orbitRelThom
/--
info: 'TopComb.bijective_orbitRelThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_orbitRelThom

#check @TopComb.GSpacePair.GHomotopic.orbit_congr
/--
info: 'TopComb.GSpacePair.GHomotopic.orbit_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.GHomotopic.orbit_congr

#check @TopComb.singularCohomologyMap_orbit_comp
/--
info: 'TopComb.singularCohomologyMap_orbit_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyMap_orbit_comp

#check @TopComb.singularCohomologyMap_orbit_id
/--
info: 'TopComb.singularCohomologyMap_orbit_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyMap_orbit_id

#check @TopComb.bijective_orbit_of_homotopy
/--
info: 'TopComb.bijective_orbit_of_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_orbit_of_homotopy

#check @TopComb.OrbitComparable
/--
info: 'TopComb.OrbitComparable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComparable

#check @TopComb.OrbitComparable.pair
/--
info: 'TopComb.OrbitComparable.pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComparable.pair

#check @TopComb.OrbitComparable.collar
/--
info: 'TopComb.OrbitComparable.collar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComparable.collar

#check @TopComb.OrbitComparable.thomPair
/--
info: 'TopComb.OrbitComparable.thomPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComparable.thomPair

#check @TopComb.bijective_relThomPairMap_collarProj
/--
info: 'TopComb.bijective_relThomPairMap_collarProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_relThomPairMap_collarProj

#check @TopComb.pairThom
/--
info: 'TopComb.pairThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairThom

#check @TopComb.collarProj_pairThom
/--
info: 'TopComb.collarProj_pairThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarProj_pairThom

#check @TopComb.pairThom_map_open
/--
info: 'TopComb.pairThom_map_open' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairThom_map_open

#check @TopComb.pairThom_restrict
/--
info: 'TopComb.pairThom_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairThom_restrict

#check @TopComb.GSpacePair.CollarRetraction.surjective_restrict_nhd
/--
info: 'TopComb.GSpacePair.CollarRetraction.surjective_restrict_nhd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.CollarRetraction.surjective_restrict_nhd

#check @TopComb.existsUnique_pairThom
/--
info: 'TopComb.existsUnique_pairThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_pairThom

#check @TopComb.pairThom_eq
/--
info: 'TopComb.pairThom_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairThom_eq

#check @TopComb.pairThom_naturality
/--
info: 'TopComb.pairThom_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairThom_naturality

#check @TopComb.bijective_pairThom
/--
info: 'TopComb.bijective_pairThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairThom

#check @TopComb.subcomplexPair
/--
info: 'TopComb.subcomplexPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subcomplexPair

#check @TopComb.nonempty_collarRetraction_subcomplex
/--
info: 'TopComb.nonempty_collarRetraction_subcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_collarRetraction_subcomplex

#check @TopComb.orbitComparable_subcomplex
/--
info: 'TopComb.orbitComparable_subcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitComparable_subcomplex

#check @TopComb.exact_iff_of_bijective
/--
info: 'TopComb.exact_iff_of_bijective' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_iff_of_bijective

#check @TopComb.GSpacePair.toRelThomPair
/--
info: 'TopComb.GSpacePair.toRelThomPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.toRelThomPair

#check @TopComb.GSpacePair.puncturedIncl
/--
info: 'TopComb.GSpacePair.puncturedIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.puncturedIncl

#check @TopComb.GSpacePair.fromPunctured
/--
info: 'TopComb.GSpacePair.fromPunctured' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.fromPunctured

#check @TopComb.GSpacePair.isEmbedding_fromPunctured
/--
info: 'TopComb.GSpacePair.isEmbedding_fromPunctured' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.isEmbedding_fromPunctured

#check @TopComb.GSpacePair.orbitImage_subset
/--
info: 'TopComb.GSpacePair.orbitImage_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.orbitImage_subset

#check @TopComb.GSpacePair.mem_relThomPair_of_punctured
/--
info: 'TopComb.GSpacePair.mem_relThomPair_of_punctured' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.mem_relThomPair_of_punctured

#check @TopComb.GSpacePair.puncturedToInner
/--
info: 'TopComb.GSpacePair.puncturedToInner' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.puncturedToInner

#check @TopComb.GSpacePair.puncturedToInner_excisionMap
/--
info: 'TopComb.GSpacePair.puncturedToInner_excisionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.puncturedToInner_excisionMap

#check @TopComb.bijective_puncturedToInner
/--
info: 'TopComb.bijective_puncturedToInner' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_puncturedToInner

#check @TopComb.openTripleHom
/--
info: 'TopComb.openTripleHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.openTripleHom

#check @TopComb.openTripleHom_apply
/--
info: 'TopComb.openTripleHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.openTripleHom_apply

#check @TopComb.orbitPairIso_tripleRestrict
/--
info: 'TopComb.orbitPairIso_tripleRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitPairIso_tripleRestrict

#check @TopComb.puncturedToInner_excisionRestrict
/--
info: 'TopComb.puncturedToInner_excisionRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.puncturedToInner_excisionRestrict

#check @TopComb.exact_openTriple
/--
info: 'TopComb.exact_openTriple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_openTriple

#check @TopComb.bijective_prodSpaceMap_collarProj
/--
info: 'TopComb.bijective_prodSpaceMap_collarProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_prodSpaceMap_collarProj

#check @TopComb.bijective_relThomPairMap_collar
/--
info: 'TopComb.bijective_relThomPairMap_collar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_relThomPairMap_collar

#check @TopComb.tripleHom
/--
info: 'TopComb.tripleHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tripleHom

#check @TopComb.collarProj_tripleHom
/--
info: 'TopComb.collarProj_tripleHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarProj_tripleHom

#check @TopComb.exact_triple
/--
info: 'TopComb.exact_triple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_triple

#check @TopPair.cupRight
/--
info: 'TopPair.cupRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.cupRight

#check @TopPair.π_cupRight
/--
info: 'TopPair.π_cupRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.π_cupRight

#check @TopPair.section_relativeThom
/--
info: 'TopPair.section_relativeThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopPair.section_relativeThom

#check @TopComb.GSpacePair.prodSpaceProj
/--
info: 'TopComb.GSpacePair.prodSpaceProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.prodSpaceProj

#check @TopComb.GSpacePair.prodSpaceZero
/--
info: 'TopComb.GSpacePair.prodSpaceZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.prodSpaceZero

#check @TopComb.GSpacePair.prodSpaceZero_proj
/--
info: 'TopComb.GSpacePair.prodSpaceZero_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.prodSpaceZero_proj

#check @TopComb.GSpacePair.prodSpaceProj_zero
/--
info: 'TopComb.GSpacePair.prodSpaceProj_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpacePair.prodSpaceProj_zero

#check @TopComb.relThomZero
/--
info: 'TopComb.relThomZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relThomZero

#check @TopComb.pairEuler
/--
info: 'TopComb.pairEuler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairEuler

#check @TopComb.pairGysinRestrict
/--
info: 'TopComb.pairGysinRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGysinRestrict

#check @TopComb.orbitEuler
/--
info: 'TopComb.orbitEuler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitEuler

#check @TopComb.orbitCupRight
/--
info: 'TopComb.orbitCupRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitCupRight

#check @TopComb.relThomZero_orbitRelThom
/--
info: 'TopComb.relThomZero_orbitRelThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relThomZero_orbitRelThom

#check @TopComb.pairEuler_restrict
/--
info: 'TopComb.pairEuler_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairEuler_restrict

#check @TopComb.pairGysinMap
/--
info: 'TopComb.pairGysinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGysinMap

#check @TopComb.exact_pairGysin
/--
info: 'TopComb.exact_pairGysin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_pairGysin
