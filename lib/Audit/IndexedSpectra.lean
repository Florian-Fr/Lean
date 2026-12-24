module

import TopComb.EquivariantHomotopy.IndexedSpectra.DiskPushing
import TopComb.EquivariantHomotopy.IndexedSpectra.Exchange
import TopComb.EquivariantHomotopy.IndexedSpectra.InducedFixedPoints
import TopComb.EquivariantHomotopy.IndexedSpectra.PointedClasses
import TopComb.EquivariantHomotopy.IndexedSpectra.ProductConnectivity
import TopComb.EquivariantHomotopy.IndexedSpectra.RepresentationSpheres
import TopComb.EquivariantHomotopy.IndexedSpectra.Spectrum
import TopComb.EquivariantHomotopy.IndexedSpectra.SpectrumAdditivity
import TopComb.EquivariantHomotopy.IndexedSpectra.SpectrumSuspension
import TopComb.EquivariantHomotopy.IndexedSpectra.SpectrumTheories
import TopComb.EquivariantHomotopy.IndexedSpectra.SphereSpectrum
import TopComb.EquivariantHomotopy.IndexedSpectra.StableSystem
import TopComb.EquivariantHomotopy.PairTheories.ConeModels
import TopComb.EquivariantHomotopy.PairTheories.HalfSmashExchange
import TopComb.EquivariantHomotopy.PairTheories.PairQuotients
import TopComb.EquivariantHomotopy.PairTheories.RelativeGroups
import TopComb.EquivariantHomotopy.PairTheories.SuspensionTransport
import TopComb.EquivariantHomotopy.PairTheories.UnstableAdditivity
import TopComb.EquivariantHomotopy.PairTheories.UnstableExact
import TopComb.EquivariantHomotopy.PairTheories.WeylSuspension
import TopComb.EquivariantHomotopy.PairTheories.WeylTheory

/-! # Axiom audit of spectra indexed by representations and of theories on pairs

Prints the definitions and results of `EquivariantHomotopy/IndexedSpectra/` (spectra indexed by the
complex representations of a group and their homology and cohomology theories) and of
`EquivariantHomotopy/PairTheories/` (the exact sequences of pairs for an unstable equivariant
homology theory, and the splitting maps of equivariant stable homotopy as transformations of
homology theories), after T. tom Dieck, *Transformation Groups*, Sections II.6 and II.7, and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/IndexedSpectra.lean`.
-/

#check @TopComb.squeezeDisk
/--
info: 'TopComb.squeezeDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.squeezeDisk

#check @TopComb.norm_squeezeDisk_le
/--
info: 'TopComb.norm_squeezeDisk_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_squeezeDisk_le

#check @TopComb.norm_squeezeDisk
/--
info: 'TopComb.norm_squeezeDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_squeezeDisk

#check @TopComb.continuous_squeezeDisk
/--
info: 'TopComb.continuous_squeezeDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_squeezeDisk

#check @TopComb.hasDiskLifting_of_embedding
/--
info: 'TopComb.hasDiskLifting_of_embedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDiskLifting_of_embedding

#check @TopComb.isOpen_dense_avoiding
/--
info: 'TopComb.isOpen_dense_avoiding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_dense_avoiding

#check @TopComb.exists_avoiding_points
/--
info: 'TopComb.exists_avoiding_points' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_avoiding_points

#check @TopComb.stretchBound
/--
info: 'TopComb.stretchBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stretchBound

#check @TopComb.stretchCoord
/--
info: 'TopComb.stretchCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stretchCoord

#check @TopComb.stretchCoord_time_zero
/--
info: 'TopComb.stretchCoord_time_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stretchCoord_time_zero

#check @TopComb.stretchCoord_of_le
/--
info: 'TopComb.stretchCoord_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stretchCoord_of_le

#check @TopComb.stretchCoord_of_ge
/--
info: 'TopComb.stretchCoord_of_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stretchCoord_of_ge

#check @TopComb.stretchCoord_zero
/--
info: 'TopComb.stretchCoord_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stretchCoord_zero

#check @TopComb.stretchCoord_one
/--
info: 'TopComb.stretchCoord_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stretchCoord_one

#check @TopComb.stretchCoord_time_one_of_notMem
/--
info: 'TopComb.stretchCoord_time_one_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stretchCoord_time_one_of_notMem

#check @TopComb.stretchCoord_time_one_of_far
/--
info: 'TopComb.stretchCoord_time_one_of_far' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stretchCoord_time_one_of_far

#check @TopComb.continuous_stretchCoord
/--
info: 'TopComb.continuous_stretchCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_stretchCoord

#check @TopComb.HasDiskPushing
/--
info: 'TopComb.HasDiskPushing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasDiskPushing

#check @TopComb.IsRelSmash.hasDiskPushing
/--
info: 'TopComb.IsRelSmash.hasDiskPushing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRelSmash.hasDiskPushing

#check @TopComb.PointedGSpace.assocHo
/--
info: 'TopComb.PointedGSpace.assocHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.assocHo

#check @TopComb.PointedGSpace.exchHo
/--
info: 'TopComb.PointedGSpace.exchHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exchHo

#check @TopComb.PointedGSpace.of_eq_of₂
/--
info: 'TopComb.PointedGSpace.of_eq_of₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.of_eq_of₂

#check @TopComb.PointedGSpace.of_eq_of₃
/--
info: 'TopComb.PointedGSpace.of_eq_of₃' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.of_eq_of₃

#check @TopComb.PointedGSpace.assocHo_hoRight_hoRight
/--
info: 'TopComb.PointedGSpace.assocHo_hoRight_hoRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.assocHo_hoRight_hoRight

#check @TopComb.PointedGSpace.assocHo_hoRight_hoLeft
/--
info: 'TopComb.PointedGSpace.assocHo_hoRight_hoLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.assocHo_hoRight_hoLeft

#check @TopComb.PointedGSpace.assocHo_hoLeft
/--
info: 'TopComb.PointedGSpace.assocHo_hoLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.assocHo_hoLeft

#check @TopComb.PointedGSpace.exchHo_hoRight_hoRight
/--
info: 'TopComb.PointedGSpace.exchHo_hoRight_hoRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exchHo_hoRight_hoRight

#check @TopComb.PointedGSpace.exchHo_hoRight_hoLeft
/--
info: 'TopComb.PointedGSpace.exchHo_hoRight_hoLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exchHo_hoRight_hoLeft

#check @TopComb.PointedGSpace.exchHo_hoLeft
/--
info: 'TopComb.PointedGSpace.exchHo_hoLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exchHo_hoLeft

#check @TopComb.PointedGSpace.exchHo_exchHo
/--
info: 'TopComb.PointedGSpace.exchHo_exchHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exchHo_exchHo

#check @TopComb.PointedGSpace.exchHo_assocHo
/--
info: 'TopComb.PointedGSpace.exchHo_assocHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exchHo_assocHo

#check @TopComb.PointedGSpace.assocHo_joinHo
/--
info: 'TopComb.PointedGSpace.assocHo_joinHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.assocHo_joinHo

#check @TopComb.PointedGSpace.exchHo_joinHo
/--
info: 'TopComb.PointedGSpace.exchHo_joinHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exchHo_joinHo

#check @TopComb.PointedGSpace.hoRight_splitHo_exchHo
/--
info: 'TopComb.PointedGSpace.hoRight_splitHo_exchHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hoRight_splitHo_exchHo

#check @TopComb.PointedGSpace.exchHo_self
/--
info: 'TopComb.PointedGSpace.exchHo_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exchHo_self

#check @TopComb.cosetInter
/--
info: 'TopComb.cosetInter' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetInter

#check @TopComb.mem_cosetInter
/--
info: 'TopComb.mem_cosetInter' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_cosetInter

#check @TopComb.DoubleCosets
/--
info: 'TopComb.DoubleCosets' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleCosets

#check @TopComb.containedCosets
/--
info: 'TopComb.containedCosets' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.containedCosets

#check @TopComb.exists_eq_mul_cosetOut_mul
/--
info: 'TopComb.exists_eq_mul_cosetOut_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_mul_cosetOut_mul

#check @TopComb.doubleCosets_eq
/--
info: 'TopComb.doubleCosets_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.doubleCosets_eq

#check @TopComb.FixedProduct
/--
info: 'TopComb.FixedProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedProduct

#check @TopComb.coinduced_apply_mul
/--
info: 'TopComb.coinduced_apply_mul' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coinduced_apply_mul

#check @TopComb.coinduced_apply_mem
/--
info: 'TopComb.coinduced_apply_mem' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coinduced_apply_mem

#check @TopComb.fixedProductValue
/--
info: 'TopComb.fixedProductValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedProductValue

#check @TopComb.fixedProductValue_eq
/--
info: 'TopComb.fixedProductValue_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedProductValue_eq

#check @TopComb.coinducedFixedHomeomorph
/--
info: 'TopComb.coinducedFixedHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coinducedFixedHomeomorph

#check @TopComb.inducedToCoinducedFixed
/--
info: 'TopComb.inducedToCoinducedFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedToCoinducedFixed

#check @TopComb.fixedToProduct
/--
info: 'TopComb.fixedToProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedToProduct

#check @TopComb.fixedProductBase
/--
info: 'TopComb.fixedProductBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedProductBase

#check @TopComb.coe_fixedToProduct
/--
info: 'TopComb.coe_fixedToProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_fixedToProduct

#check @TopComb.fixedToProduct_eq_base_iff
/--
info: 'TopComb.fixedToProduct_eq_base_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedToProduct_eq_base_iff

#check @TopComb.fixedToProduct_of_eq_base
/--
info: 'TopComb.fixedToProduct_of_eq_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedToProduct_of_eq_base

#check @TopComb.pointedInduced_cases
/--
info: 'TopComb.pointedInduced_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedInduced_cases

#check @TopComb.mul_mem_of_apply_ne
/--
info: 'TopComb.mul_mem_of_apply_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_mem_of_apply_ne

#check @TopComb.inducedToCoinduced_apply_mul
/--
info: 'TopComb.inducedToCoinduced_apply_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedToCoinduced_apply_mul

#check @TopComb.fixedToProduct_of_notMem
/--
info: 'TopComb.fixedToProduct_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedToProduct_of_notMem

#check @TopComb.fixedToProduct_or
/--
info: 'TopComb.fixedToProduct_or' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedToProduct_or

#check @TopComb.fixedSection
/--
info: 'TopComb.fixedSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSection

#check @TopComb.continuous_fixedSection
/--
info: 'TopComb.continuous_fixedSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_fixedSection

#check @TopComb.fixedToProduct_section_self
/--
info: 'TopComb.fixedToProduct_section_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedToProduct_section_self

#check @TopComb.fixedToProduct_section_of_ne
/--
info: 'TopComb.fixedToProduct_section_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedToProduct_section_of_ne

#check @TopComb.exists_fixedSection_eq
/--
info: 'TopComb.exists_fixedSection_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fixedSection_eq

#check @TopComb.mem_range_fixedToProduct
/--
info: 'TopComb.mem_range_fixedToProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_fixedToProduct

#check @TopComb.isClosed_fixedProductBase
/--
info: 'TopComb.isClosed_fixedProductBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_fixedProductBase

#check @TopComb.isEmbedding_fixedToProduct
/--
info: 'TopComb.isEmbedding_fixedToProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_fixedToProduct

#check @TopComb.isNConnected_inducedToCoinduced_of_hasDiskPushing
/--
info: 'TopComb.isNConnected_inducedToCoinduced_of_hasDiskPushing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_inducedToCoinduced_of_hasDiskPushing

#check @TopComb.isNConnected_inducedToCoinduced
/--
info: 'TopComb.isNConnected_inducedToCoinduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_inducedToCoinduced

#check @TopComb.Smash.liftMap
/--
info: 'TopComb.Smash.liftMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.liftMap

#check @TopComb.Smash.liftMap_mk
/--
info: 'TopComb.Smash.liftMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.liftMap_mk

#check @TopComb.Smash.desc₂
/--
info: 'TopComb.Smash.desc₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.desc₂

#check @TopComb.Smash.desc₂_mk
/--
info: 'TopComb.Smash.desc₂_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.desc₂_mk

#check @TopComb.Smash.map_ext₂
/--
info: 'TopComb.Smash.map_ext₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.map_ext₂

#check @TopComb.Smash.isOpen_image_mk
/--
info: 'TopComb.Smash.isOpen_image_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.isOpen_image_mk

#check @TopComb.Smash.continuous_prod_of_collapse
/--
info: 'TopComb.Smash.continuous_prod_of_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.continuous_prod_of_collapse

#check @TopComb.PointedGSpace.HoMap
/--
info: 'TopComb.PointedGSpace.HoMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HoMap

#check @TopComb.PointedGSpace.HoMap.of
/--
info: 'TopComb.PointedGSpace.HoMap.of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HoMap.of

#check @TopComb.PointedGSpace.HoMap.of_eq_of_homotopic
/--
info: 'TopComb.PointedGSpace.HoMap.of_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HoMap.of_eq_of_homotopic

#check @TopComb.PointedGSpace.HoMap.comp
/--
info: 'TopComb.PointedGSpace.HoMap.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HoMap.comp

#check @TopComb.PointedGSpace.HoMap.of_comp_of
/--
info: 'TopComb.PointedGSpace.HoMap.of_comp_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HoMap.of_comp_of

#check @TopComb.PointedGSpace.HoMap.id
/--
info: 'TopComb.PointedGSpace.HoMap.id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HoMap.id

#check @TopComb.PointedGSpace.HoMap.zero
/--
info: 'TopComb.PointedGSpace.HoMap.zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HoMap.zero

#check @TopComb.PointedGSpace.HoMap.comp_id
/--
info: 'TopComb.PointedGSpace.HoMap.comp_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HoMap.comp_id

#check @TopComb.PointedGSpace.HoMap.id_comp
/--
info: 'TopComb.PointedGSpace.HoMap.id_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HoMap.id_comp

#check @TopComb.PointedGSpace.HoMap.comp_assoc
/--
info: 'TopComb.PointedGSpace.HoMap.comp_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HoMap.comp_assoc

#check @TopComb.PointedGSpace.HoMap.zero_comp
/--
info: 'TopComb.PointedGSpace.HoMap.zero_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HoMap.zero_comp

#check @TopComb.PointedGSpace.HoMap.comp_zero
/--
info: 'TopComb.PointedGSpace.HoMap.comp_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HoMap.comp_zero

#check @TopComb.PointedGSpace.HoMap.comp_eq_comp_left
/--
info: 'TopComb.PointedGSpace.HoMap.comp_eq_comp_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HoMap.comp_eq_comp_left

#check @TopComb.PointedGSpace.smash
/--
info: 'TopComb.PointedGSpace.smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smash

#check @TopComb.PointedGSpace.smk
/--
info: 'TopComb.PointedGSpace.smk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smk

#check @TopComb.PointedGSpace.hom_ext
/--
info: 'TopComb.PointedGSpace.hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hom_ext

#check @TopComb.PointedGSpace.of_eq_of
/--
info: 'TopComb.PointedGSpace.of_eq_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.of_eq_of

#check @TopComb.PointedGSpace.mapRight
/--
info: 'TopComb.PointedGSpace.mapRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.mapRight

#check @TopComb.PointedGSpace.mapLeft
/--
info: 'TopComb.PointedGSpace.mapLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.mapLeft

#check @TopComb.PointedGSpace.mapRight_smk
/--
info: 'TopComb.PointedGSpace.mapRight_smk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.mapRight_smk

#check @TopComb.PointedGSpace.mapLeft_smk
/--
info: 'TopComb.PointedGSpace.mapLeft_smk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.mapLeft_smk

#check @TopComb.PointedGSpace.hoRight
/--
info: 'TopComb.PointedGSpace.hoRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hoRight

#check @TopComb.PointedGSpace.hoLeft
/--
info: 'TopComb.PointedGSpace.hoLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hoLeft

#check @TopComb.PointedGSpace.hoRight_of
/--
info: 'TopComb.PointedGSpace.hoRight_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hoRight_of

#check @TopComb.PointedGSpace.hoLeft_of
/--
info: 'TopComb.PointedGSpace.hoLeft_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hoLeft_of

#check @TopComb.PointedGSpace.hoRight_id
/--
info: 'TopComb.PointedGSpace.hoRight_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hoRight_id

#check @TopComb.PointedGSpace.hoLeft_id
/--
info: 'TopComb.PointedGSpace.hoLeft_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hoLeft_id

#check @TopComb.PointedGSpace.hoRight_comp
/--
info: 'TopComb.PointedGSpace.hoRight_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hoRight_comp

#check @TopComb.PointedGSpace.hoLeft_comp
/--
info: 'TopComb.PointedGSpace.hoLeft_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hoLeft_comp

#check @TopComb.PointedGSpace.hoRight_zero
/--
info: 'TopComb.PointedGSpace.hoRight_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hoRight_zero

#check @TopComb.PointedGSpace.hoLeft_hoRight
/--
info: 'TopComb.PointedGSpace.hoLeft_hoRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hoLeft_hoRight

#check @TopComb.PointedGSpace.assocLeft
/--
info: 'TopComb.PointedGSpace.assocLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.assocLeft

#check @TopComb.PointedGSpace.exchange
/--
info: 'TopComb.PointedGSpace.exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exchange

#check @TopComb.PointedGSpace.assocLeft_smk
/--
info: 'TopComb.PointedGSpace.assocLeft_smk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.assocLeft_smk

#check @TopComb.PointedGSpace.exchange_smk
/--
info: 'TopComb.PointedGSpace.exchange_smk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exchange_smk

#check @TopComb.PointedGSpace.hom_ext₂
/--
info: 'TopComb.PointedGSpace.hom_ext₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hom_ext₂

#check @TopComb.PointedGSpace.hom_ext₃
/--
info: 'TopComb.PointedGSpace.hom_ext₃' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hom_ext₃

#check @TopComb.PointedGSpace.exchange_naturality
/--
info: 'TopComb.PointedGSpace.exchange_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exchange_naturality

#check @TopComb.PointedGSpace.HasCollapse
/--
info: 'TopComb.PointedGSpace.HasCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HasCollapse

#check @TopComb.PointedGSpace.exchangeInv
/--
info: 'TopComb.PointedGSpace.exchangeInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exchangeInv

#check @TopComb.PointedGSpace.exchangeInv_smk
/--
info: 'TopComb.PointedGSpace.exchangeInv_smk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exchangeInv_smk

#check @TopComb.PointedGSpace.exchange_comp_exchangeInv
/--
info: 'TopComb.PointedGSpace.exchange_comp_exchangeInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exchange_comp_exchangeInv

#check @TopComb.PointedGSpace.exchangeInv_comp_exchange
/--
info: 'TopComb.PointedGSpace.exchangeInv_comp_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exchangeInv_comp_exchange

#check @TopComb.isNConnected_of_range_eq
/--
info: 'TopComb.isNConnected_of_range_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_of_range_eq

#check @TopComb.isEmbedding_of_leftInverses
/--
info: 'TopComb.isEmbedding_of_leftInverses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_of_leftInverses

#check @TopComb.PointedGSpace.wedgeToProduct
/--
info: 'TopComb.PointedGSpace.wedgeToProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.wedgeToProduct

#check @TopComb.PointedGSpace.wedgeToProduct_incl_self
/--
info: 'TopComb.PointedGSpace.wedgeToProduct_incl_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.wedgeToProduct_incl_self

#check @TopComb.PointedGSpace.wedgeToProduct_incl_of_ne
/--
info: 'TopComb.PointedGSpace.wedgeToProduct_incl_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.wedgeToProduct_incl_of_ne

#check @TopComb.PointedGSpace.wedgeToProduct_pt
/--
info: 'TopComb.PointedGSpace.wedgeToProduct_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.wedgeToProduct_pt

#check @TopComb.PointedGSpace.mem_range_wedgeToProduct
/--
info: 'TopComb.PointedGSpace.mem_range_wedgeToProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.mem_range_wedgeToProduct

#check @TopComb.PointedGSpace.isEmbedding_wedgeToProduct
/--
info: 'TopComb.PointedGSpace.isEmbedding_wedgeToProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isEmbedding_wedgeToProduct

#check @TopComb.PointedGSpace.isNConnected_wedgeToProduct
/--
info: 'TopComb.PointedGSpace.isNConnected_wedgeToProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isNConnected_wedgeToProduct

#check @TopComb.IsRelSmash.isClosed_base
/--
info: 'TopComb.IsRelSmash.isClosed_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRelSmash.isClosed_base

#check @TopComb.fixedSuspBase
/--
info: 'TopComb.fixedSuspBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSuspBase

#check @TopComb.isClosed_fixedSuspBase
/--
info: 'TopComb.isClosed_fixedSuspBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_fixedSuspBase

#check @TopComb.hasDiskPushing_fixedPoints
/--
info: 'TopComb.hasDiskPushing_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDiskPushing_fixedPoints

#check @TopComb.hasDiskPushing_repSuspension
/--
info: 'TopComb.hasDiskPushing_repSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDiskPushing_repSuspension

#check @TopComb.HasBoundedOrbits
/--
info: 'TopComb.HasBoundedOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasBoundedOrbits

#check @TopComb.hasBoundedOrbits_of_finite
/--
info: 'TopComb.hasBoundedOrbits_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasBoundedOrbits_of_finite

#check @TopComb.hasBoundedOrbits_of_compactSpace
/--
info: 'TopComb.hasBoundedOrbits_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasBoundedOrbits_of_compactSpace

#check @TopComb.HasBoundedOrbits.prod
/--
info: 'TopComb.HasBoundedOrbits.prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasBoundedOrbits.prod

#check @TopComb.InvariantlyNormed
/--
info: 'TopComb.InvariantlyNormed' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvariantlyNormed

#check @TopComb.InvariantlyNormed.supNorm
/--
info: 'TopComb.InvariantlyNormed.supNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvariantlyNormed.supNorm

#check @TopComb.InvariantlyNormed.supNorm_real_smul
/--
info: 'TopComb.InvariantlyNormed.supNorm_real_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvariantlyNormed.supNorm_real_smul

#check @TopComb.InvariantlyNormed.supNorm_add_le
/--
info: 'TopComb.InvariantlyNormed.supNorm_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvariantlyNormed.supNorm_add_le

#check @TopComb.InvariantlyNormed.supNorm_eq_zero_iff
/--
info: 'TopComb.InvariantlyNormed.supNorm_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvariantlyNormed.supNorm_eq_zero_iff

#check @TopComb.InvariantlyNormed.core
/--
info: 'TopComb.InvariantlyNormed.core' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvariantlyNormed.core

#check @TopComb.InvariantlyNormed.supNorm_smul
/--
info: 'TopComb.InvariantlyNormed.supNorm_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvariantlyNormed.supNorm_smul

#check @TopComb.PointedGSpace.repSphere
/--
info: 'TopComb.PointedGSpace.repSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.repSphere

#check @TopComb.PointedGSpace.HasCollapse.of_homeomorph
/--
info: 'TopComb.PointedGSpace.HasCollapse.of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.HasCollapse.of_homeomorph

#check @TopComb.PointedGSpace.hasCollapse_repSphere_of_norm
/--
info: 'TopComb.PointedGSpace.hasCollapse_repSphere_of_norm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hasCollapse_repSphere_of_norm

#check @TopComb.PointedGSpace.repSphereMap
/--
info: 'TopComb.PointedGSpace.repSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.repSphereMap

#check @TopComb.PointedGSpace.hasCollapse_repSphere
/--
info: 'TopComb.PointedGSpace.hasCollapse_repSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hasCollapse_repSphere

#check @TopComb.ComplexRep.Iso
/--
info: 'TopComb.ComplexRep.Iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Iso

#check @TopComb.ComplexRep.Iso.refl_apply
/--
info: 'TopComb.ComplexRep.Iso.refl_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Iso.refl_apply

#check @TopComb.ComplexRep.Iso.trans_apply
/--
info: 'TopComb.ComplexRep.Iso.trans_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Iso.trans_apply

#check @TopComb.ComplexRep.Iso.symm_apply_apply
/--
info: 'TopComb.ComplexRep.Iso.symm_apply_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Iso.symm_apply_apply

#check @TopComb.ComplexRep.Iso.apply_symm_apply
/--
info: 'TopComb.ComplexRep.Iso.apply_symm_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Iso.apply_symm_apply

#check @TopComb.ComplexRep.Iso.prod
/--
info: 'TopComb.ComplexRep.Iso.prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Iso.prod

#check @TopComb.ComplexRep.Iso.swap
/--
info: 'TopComb.ComplexRep.Iso.swap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Iso.swap

#check @TopComb.ComplexRep.Iso.assoc
/--
info: 'TopComb.ComplexRep.Iso.assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Iso.assoc

#check @TopComb.ComplexRep.Iso.prod_apply
/--
info: 'TopComb.ComplexRep.Iso.prod_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Iso.prod_apply

#check @TopComb.ComplexRep.Iso.swap_apply
/--
info: 'TopComb.ComplexRep.Iso.swap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Iso.swap_apply

#check @TopComb.ComplexRep.Iso.assoc_apply
/--
info: 'TopComb.ComplexRep.Iso.assoc_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Iso.assoc_apply

#check @TopComb.ComplexRep.Iso.assoc_symm_apply
/--
info: 'TopComb.ComplexRep.Iso.assoc_symm_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Iso.assoc_symm_apply

#check @TopComb.ComplexRep.Iso.real
/--
info: 'TopComb.ComplexRep.Iso.real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Iso.real

#check @TopComb.ComplexModule.toRep
/--
info: 'TopComb.ComplexModule.toRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexModule.toRep

#check @TopComb.ComplexRep.exists_iso_toRep
/--
info: 'TopComb.ComplexRep.exists_iso_toRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.exists_iso_toRep

#check @TopComb.PointedGSpace.susp
/--
info: 'TopComb.PointedGSpace.susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.susp

#check @TopComb.PointedGSpace.sumMap
/--
info: 'TopComb.PointedGSpace.sumMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.sumMap

#check @TopComb.PointedGSpace.sumInv
/--
info: 'TopComb.PointedGSpace.sumInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.sumInv

#check @TopComb.PointedGSpace.sumMap_smk
/--
info: 'TopComb.PointedGSpace.sumMap_smk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.sumMap_smk

#check @TopComb.PointedGSpace.sumInv_sumMap
/--
info: 'TopComb.PointedGSpace.sumInv_sumMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.sumInv_sumMap

#check @TopComb.PointedGSpace.sumMap_sumInv
/--
info: 'TopComb.PointedGSpace.sumMap_sumInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.sumMap_sumInv

#check @TopComb.PointedGSpace.of_sumMap_comp_of_sumInv
/--
info: 'TopComb.PointedGSpace.of_sumMap_comp_of_sumInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.of_sumMap_comp_of_sumInv

#check @TopComb.PointedGSpace.of_sumInv_comp_of_sumMap
/--
info: 'TopComb.PointedGSpace.of_sumInv_comp_of_sumMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.of_sumInv_comp_of_sumMap

#check @TopComb.PointedGSpace.of_sumMap_naturality
/--
info: 'TopComb.PointedGSpace.of_sumMap_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.of_sumMap_naturality

#check @TopComb.PointedGSpace.of_sumInv_naturality
/--
info: 'TopComb.PointedGSpace.of_sumInv_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.of_sumInv_naturality

#check @TopComb.PointedGSpace.of_sumInv_eq_of_sumMap_eq
/--
info: 'TopComb.PointedGSpace.of_sumInv_eq_of_sumMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.of_sumInv_eq_of_sumMap_eq

#check @TopComb.PointedGSpace.of_sumMap_eq_of_path
/--
info: 'TopComb.PointedGSpace.of_sumMap_eq_of_path' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.of_sumMap_eq_of_path

#check @TopComb.PointedGSpace.of_sumMap_eq
/--
info: 'TopComb.PointedGSpace.of_sumMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.of_sumMap_eq

#check @TopComb.PointedGSpace.splitHo
/--
info: 'TopComb.PointedGSpace.splitHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.splitHo

#check @TopComb.PointedGSpace.joinHo
/--
info: 'TopComb.PointedGSpace.joinHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.joinHo

#check @TopComb.PointedGSpace.joinHo_eq
/--
info: 'TopComb.PointedGSpace.joinHo_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.joinHo_eq

#check @TopComb.PointedGSpace.splitHo_eq
/--
info: 'TopComb.PointedGSpace.splitHo_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.splitHo_eq

#check @TopComb.PointedGSpace.joinHo_splitHo
/--
info: 'TopComb.PointedGSpace.joinHo_splitHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.joinHo_splitHo

#check @TopComb.PointedGSpace.splitHo_joinHo
/--
info: 'TopComb.PointedGSpace.splitHo_joinHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.splitHo_joinHo

#check @TopComb.PointedGSpace.isoHo
/--
info: 'TopComb.PointedGSpace.isoHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isoHo

#check @TopComb.PointedGSpace.joinHo_isoHo
/--
info: 'TopComb.PointedGSpace.joinHo_isoHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.joinHo_isoHo

#check @TopComb.PointedGSpace.splitHo_isoHo
/--
info: 'TopComb.PointedGSpace.splitHo_isoHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.splitHo_isoHo

#check @TopComb.PointedGSpace.joinHo_joinHo
/--
info: 'TopComb.PointedGSpace.joinHo_joinHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.joinHo_joinHo

#check @TopComb.PointedGSpace.stabHo
/--
info: 'TopComb.PointedGSpace.stabHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.stabHo

#check @TopComb.PointedGSpace.stabHo_eq
/--
info: 'TopComb.PointedGSpace.stabHo_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.stabHo_eq

#check @TopComb.PointedGSpace.stabHo_comp
/--
info: 'TopComb.PointedGSpace.stabHo_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.stabHo_comp

#check @TopComb.PointedGSpace.stabHo_comp_hoRight
/--
info: 'TopComb.PointedGSpace.stabHo_comp_hoRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.stabHo_comp_hoRight

#check @TopComb.PointedGSpace.hoLeft_isoHo_stabHo
/--
info: 'TopComb.PointedGSpace.hoLeft_isoHo_stabHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hoLeft_isoHo_stabHo

#check @TopComb.PointedGSpace.joinHo_stabHo_stabHo
/--
info: 'TopComb.PointedGSpace.joinHo_stabHo_stabHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.joinHo_stabHo_stabHo

#check @TopComb.IndexedSpectrum
/--
info: 'TopComb.IndexedSpectrum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrum

#check @TopComb.HomotopySpectrum
/--
info: 'TopComb.HomotopySpectrum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum

#check @TopComb.IndexedSpectrum.of_h_self
/--
info: 'TopComb.IndexedSpectrum.of_h_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrum.of_h_self

#check @TopComb.IndexedSpectrum.of_h_comp_of_str
/--
info: 'TopComb.IndexedSpectrum.of_h_comp_of_str' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrum.of_h_comp_of_str

#check @TopComb.IndexedSpectrum.toHomotopySpectrum
/--
info: 'TopComb.IndexedSpectrum.toHomotopySpectrum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedSpectrum.toHomotopySpectrum

#check @TopComb.HomotopySpectrum.str_eq
/--
info: 'TopComb.HomotopySpectrum.str_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.str_eq

#check @TopComb.HomotopySpectrum.smash
/--
info: 'TopComb.HomotopySpectrum.smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.smash

#check @TopComb.HomotopySpectrum.Hom
/--
info: 'TopComb.HomotopySpectrum.Hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.Hom

#check @TopComb.HomotopySpectrum.smashHom
/--
info: 'TopComb.HomotopySpectrum.smashHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.smashHom

#check @TopComb.PointedGSpace.instAddCommGroupHoMap
/--
info: 'TopComb.PointedGSpace.instAddCommGroupHoMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.instAddCommGroupHoMap

#check @TopComb.PointedGSpace.hoMap_add_def
/--
info: 'TopComb.PointedGSpace.hoMap_add_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hoMap_add_def

#check @TopComb.PointedGSpace.hoMap_zero_def
/--
info: 'TopComb.PointedGSpace.hoMap_zero_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hoMap_zero_def

#check @TopComb.PointedGSpace.comp_add
/--
info: 'TopComb.PointedGSpace.comp_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.comp_add

#check @TopComb.PointedGSpace.add_comp_hoRight
/--
info: 'TopComb.PointedGSpace.add_comp_hoRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.add_comp_hoRight

#check @TopComb.PointedGSpace.stabHo_add
/--
info: 'TopComb.PointedGSpace.stabHo_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.stabHo_add

#check @TopComb.HomotopySpectrum.system
/--
info: 'TopComb.HomotopySpectrum.system' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.system

#check @TopComb.SpectrumClasses
/--
info: 'TopComb.SpectrumClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectrumClasses

#check @TopComb.SpectrumClasses.rep
/--
info: 'TopComb.SpectrumClasses.rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectrumClasses.rep

#check @TopComb.SpectrumClasses.rep_eq_rep_iff
/--
info: 'TopComb.SpectrumClasses.rep_eq_rep_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectrumClasses.rep_eq_rep_iff

#check @TopComb.SpectrumClasses.rep_str_stabHo
/--
info: 'TopComb.SpectrumClasses.rep_str_stabHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectrumClasses.rep_str_stabHo

#check @TopComb.SpectrumClasses.exists_rep_eq
/--
info: 'TopComb.SpectrumClasses.exists_rep_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectrumClasses.exists_rep_eq

#check @TopComb.SpectrumClasses.rep_add
/--
info: 'TopComb.SpectrumClasses.rep_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectrumClasses.rep_add

#check @TopComb.SpectrumClasses.rep_zero
/--
info: 'TopComb.SpectrumClasses.rep_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectrumClasses.rep_zero

#check @TopComb.SpectrumClasses.exists_eq_zero
/--
info: 'TopComb.SpectrumClasses.exists_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectrumClasses.exists_eq_zero

#check @TopComb.SpectrumClasses.mapFun
/--
info: 'TopComb.SpectrumClasses.mapFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectrumClasses.mapFun

#check @TopComb.SpectrumClasses.mapFun_rep
/--
info: 'TopComb.SpectrumClasses.mapFun_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectrumClasses.mapFun_rep

#check @TopComb.SpectrumClasses.map
/--
info: 'TopComb.SpectrumClasses.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectrumClasses.map

#check @TopComb.SpectrumClasses.map_rep
/--
info: 'TopComb.SpectrumClasses.map_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpectrumClasses.map_rep

#check @TopComb.IsWedgeTopology.exists_finite_smash
/--
info: 'TopComb.IsWedgeTopology.exists_finite_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWedgeTopology.exists_finite_smash

#check @TopComb.HomotopySpectrum.exists_mapHom_eq
/--
info: 'TopComb.HomotopySpectrum.exists_mapHom_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.exists_mapHom_eq

#check @TopComb.HomotopySpectrum.exists_gradedMap_finiteRetract_eq
/--
info: 'TopComb.HomotopySpectrum.exists_gradedMap_finiteRetract_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.exists_gradedMap_finiteRetract_eq

#check @TopComb.HomotopySpectrum.isAdditive_homology
/--
info: 'TopComb.HomotopySpectrum.isAdditive_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.isAdditive_homology

#check @TopComb.PointedGSpace.exchHo_sumMap
/--
info: 'TopComb.PointedGSpace.exchHo_sumMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exchHo_sumMap

#check @TopComb.PointedGSpace.exchHo_sumMap'
/--
info: 'TopComb.PointedGSpace.exchHo_sumMap'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exchHo_sumMap'

#check @TopComb.PointedGSpace.exists_exchHo_inverse
/--
info: 'TopComb.PointedGSpace.exists_exchHo_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_exchHo_inverse

#check @TopComb.HomotopySpectrum.Classes
/--
info: 'TopComb.HomotopySpectrum.Classes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.Classes

#check @TopComb.HomotopySpectrum.rep
/--
info: 'TopComb.HomotopySpectrum.rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.rep

#check @TopComb.HomotopySpectrum.exists_rep_eq
/--
info: 'TopComb.HomotopySpectrum.exists_rep_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.exists_rep_eq

#check @TopComb.HomotopySpectrum.bond
/--
info: 'TopComb.HomotopySpectrum.bond' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.bond

#check @TopComb.HomotopySpectrum.str_comp_stabHo
/--
info: 'TopComb.HomotopySpectrum.str_comp_stabHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.str_comp_stabHo

#check @TopComb.HomotopySpectrum.rep_bond
/--
info: 'TopComb.HomotopySpectrum.rep_bond' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.rep_bond

#check @TopComb.HomotopySpectrum.bond_eq
/--
info: 'TopComb.HomotopySpectrum.bond_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.bond_eq

#check @TopComb.HomotopySpectrum.bond_zero
/--
info: 'TopComb.HomotopySpectrum.bond_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.bond_zero

#check @TopComb.HomotopySpectrum.rep_add
/--
info: 'TopComb.HomotopySpectrum.rep_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.rep_add

#check @TopComb.HomotopySpectrum.rep_zero
/--
info: 'TopComb.HomotopySpectrum.rep_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.rep_zero

#check @TopComb.HomotopySpectrum.exists_bond_eq_zero
/--
info: 'TopComb.HomotopySpectrum.exists_bond_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.exists_bond_eq_zero

#check @TopComb.HomotopySpectrum.mapHom
/--
info: 'TopComb.HomotopySpectrum.mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.mapHom

#check @TopComb.HomotopySpectrum.mapHom_rep
/--
info: 'TopComb.HomotopySpectrum.mapHom_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.mapHom_rep

#check @TopComb.HomotopySpectrum.mapHom_id
/--
info: 'TopComb.HomotopySpectrum.mapHom_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.mapHom_id

#check @TopComb.HomotopySpectrum.mapHom_mapHom
/--
info: 'TopComb.HomotopySpectrum.mapHom_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.mapHom_mapHom

#check @TopComb.HomotopySpectrum.mapHom_zero_right
/--
info: 'TopComb.HomotopySpectrum.mapHom_zero_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.mapHom_zero_right

#check @TopComb.HomotopySpectrum.mapHom_zero_left
/--
info: 'TopComb.HomotopySpectrum.mapHom_zero_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.mapHom_zero_left

#check @TopComb.HomotopySpectrum.mapEquiv
/--
info: 'TopComb.HomotopySpectrum.mapEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.mapEquiv

#check @TopComb.HomotopySpectrum.suspendRep
/--
info: 'TopComb.HomotopySpectrum.suspendRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspendRep

#check @TopComb.HomotopySpectrum.suspendRep_bond
/--
info: 'TopComb.HomotopySpectrum.suspendRep_bond' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspendRep_bond

#check @TopComb.HomotopySpectrum.suspendRep_zero
/--
info: 'TopComb.HomotopySpectrum.suspendRep_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspendRep_zero

#check @TopComb.HomotopySpectrum.hoRight_add_comp_exchHo
/--
info: 'TopComb.HomotopySpectrum.hoRight_add_comp_exchHo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.hoRight_add_comp_exchHo

#check @TopComb.HomotopySpectrum.suspendFun
/--
info: 'TopComb.HomotopySpectrum.suspendFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspendFun

#check @TopComb.HomotopySpectrum.suspendFun_rep
/--
info: 'TopComb.HomotopySpectrum.suspendFun_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspendFun_rep

#check @TopComb.HomotopySpectrum.suspend
/--
info: 'TopComb.HomotopySpectrum.suspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspend

#check @TopComb.HomotopySpectrum.suspend_rep
/--
info: 'TopComb.HomotopySpectrum.suspend_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspend_rep

#check @TopComb.HomotopySpectrum.suspend_mapHom
/--
info: 'TopComb.HomotopySpectrum.suspend_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspend_mapHom

#check @TopComb.HomotopySpectrum.suspend_suspend
/--
info: 'TopComb.HomotopySpectrum.suspend_suspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspend_suspend

#check @TopComb.HomotopySpectrum.bijective_suspend_complex
/--
info: 'TopComb.HomotopySpectrum.bijective_suspend_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.bijective_suspend_complex

#check @TopComb.HomotopySpectrum.bijective_suspend
/--
info: 'TopComb.HomotopySpectrum.bijective_suspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.bijective_suspend

#check @TopComb.hasBoundedOrbits_trivialRep
/--
info: 'TopComb.hasBoundedOrbits_trivialRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasBoundedOrbits_trivialRep

#check @TopComb.HomotopySpectrum.bond_hoRight
/--
info: 'TopComb.HomotopySpectrum.bond_hoRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.bond_hoRight

#check @TopComb.HomotopySpectrum.bond_comp_hoRight
/--
info: 'TopComb.HomotopySpectrum.bond_comp_hoRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.bond_comp_hoRight

#check @TopComb.HomotopySpectrum.continuous_mapRight_family
/--
info: 'TopComb.HomotopySpectrum.continuous_mapRight_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.continuous_mapRight_family

#check @TopComb.HomotopySpectrum.exists_factor_suspension
/--
info: 'TopComb.HomotopySpectrum.exists_factor_suspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.exists_factor_suspension

#check @TopComb.HomotopySpectrum.exact_right
/--
info: 'TopComb.HomotopySpectrum.exact_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.exact_right

#check @TopComb.HomotopySpectrum.exists_smashCone
/--
info: 'TopComb.HomotopySpectrum.exists_smashCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.exists_smashCone

#check @TopComb.HomotopySpectrum.exact_right_smash
/--
info: 'TopComb.HomotopySpectrum.exact_right_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.exact_right_smash

#check @TopComb.HomotopySpectrum.exact_left
/--
info: 'TopComb.HomotopySpectrum.exact_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.exact_left

#check @TopComb.HomotopySpectrum.exact_left_smash
/--
info: 'TopComb.HomotopySpectrum.exact_left_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.exact_left_smash

#check @TopComb.HomotopySpectrum.Graded
/--
info: 'TopComb.HomotopySpectrum.Graded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.Graded

#check @TopComb.HomotopySpectrum.instAddCommGroupGraded
/--
info: 'TopComb.HomotopySpectrum.instAddCommGroupGraded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.instAddCommGroupGraded

#check @TopComb.HomotopySpectrum.gradedMap
/--
info: 'TopComb.HomotopySpectrum.gradedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.gradedMap

#check @TopComb.HomotopySpectrum.gradedMap_id
/--
info: 'TopComb.HomotopySpectrum.gradedMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.gradedMap_id

#check @TopComb.HomotopySpectrum.gradedMap_gradedMap
/--
info: 'TopComb.HomotopySpectrum.gradedMap_gradedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.gradedMap_gradedMap

#check @TopComb.HomotopySpectrum.suspendOneEquiv
/--
info: 'TopComb.HomotopySpectrum.suspendOneEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.suspendOneEquiv

#check @TopComb.HomotopySpectrum.congrLeft
/--
info: 'TopComb.HomotopySpectrum.congrLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.congrLeft

#check @TopComb.HomotopySpectrum.congrRight
/--
info: 'TopComb.HomotopySpectrum.congrRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.congrRight

#check @TopComb.HomotopySpectrum.gradedSuspendRight
/--
info: 'TopComb.HomotopySpectrum.gradedSuspendRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.gradedSuspendRight

#check @TopComb.HomotopySpectrum.gradedSuspendLeft
/--
info: 'TopComb.HomotopySpectrum.gradedSuspendLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.gradedSuspendLeft

#check @TopComb.HomotopySpectrum.gradedSuspendRight_naturality
/--
info: 'TopComb.HomotopySpectrum.gradedSuspendRight_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.gradedSuspendRight_naturality

#check @TopComb.HomotopySpectrum.gradedSuspendLeft_naturality
/--
info: 'TopComb.HomotopySpectrum.gradedSuspendLeft_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.gradedSuspendLeft_naturality

#check @TopComb.HomotopySpectrum.graded_exact_right
/--
info: 'TopComb.HomotopySpectrum.graded_exact_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.graded_exact_right

#check @TopComb.HomotopySpectrum.graded_exact_left
/--
info: 'TopComb.HomotopySpectrum.graded_exact_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.graded_exact_left

#check @TopComb.HomotopySpectrum.of_map_comp
/--
info: 'TopComb.HomotopySpectrum.of_map_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.of_map_comp

#check @TopComb.HomotopySpectrum.homology
/--
info: 'TopComb.HomotopySpectrum.homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.homology

#check @TopComb.HomotopySpectrum.gradedCongr
/--
info: 'TopComb.HomotopySpectrum.gradedCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.gradedCongr

#check @TopComb.HomotopySpectrum.gradedCongr_naturality
/--
info: 'TopComb.HomotopySpectrum.gradedCongr_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.gradedCongr_naturality

#check @TopComb.HomotopySpectrum.cohomologySuspension
/--
info: 'TopComb.HomotopySpectrum.cohomologySuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.cohomologySuspension

#check @TopComb.HomotopySpectrum.cohomology
/--
info: 'TopComb.HomotopySpectrum.cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySpectrum.cohomology

#check @TopComb.ComplexRep.model
/--
info: 'TopComb.ComplexRep.model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.model

#check @TopComb.ComplexRep.exists_model_iso
/--
info: 'TopComb.ComplexRep.exists_model_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.exists_model_iso

#check @TopComb.ComplexRep.model_eq
/--
info: 'TopComb.ComplexRep.model_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.model_eq

#check @TopComb.ComplexRep.Iso.ofEq
/--
info: 'TopComb.ComplexRep.Iso.ofEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Iso.ofEq

#check @TopComb.ComplexRep.Iso.ofEq_ofEq
/--
info: 'TopComb.ComplexRep.Iso.ofEq_ofEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Iso.ofEq_ofEq

#check @TopComb.ComplexRep.modelIso
/--
info: 'TopComb.ComplexRep.modelIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.modelIso

#check @TopComb.ComplexRep.modelIso_modelIso
/--
info: 'TopComb.ComplexRep.modelIso_modelIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.modelIso_modelIso

#check @TopComb.PointedGSpace.isoHo_eq
/--
info: 'TopComb.PointedGSpace.isoHo_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isoHo_eq

#check @TopComb.PointedGSpace.sphereMul
/--
info: 'TopComb.PointedGSpace.sphereMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.sphereMul

#check @TopComb.PointedGSpace.sphereMul_smk
/--
info: 'TopComb.PointedGSpace.sphereMul_smk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.sphereMul_smk

#check @TopComb.PointedGSpace.of_sphereMul_trans
/--
info: 'TopComb.PointedGSpace.of_sphereMul_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.of_sphereMul_trans

#check @TopComb.PointedGSpace.of_sphereMul_eq
/--
info: 'TopComb.PointedGSpace.of_sphereMul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.of_sphereMul_eq

#check @TopComb.PointedGSpace.hoLeft_sphereMul
/--
info: 'TopComb.PointedGSpace.hoLeft_sphereMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.hoLeft_sphereMul

#check @TopComb.of_repSphereMap_symm_comp
/--
info: 'TopComb.of_repSphereMap_symm_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.of_repSphereMap_symm_comp

#check @TopComb.sphereSpectrum
/--
info: 'TopComb.sphereSpectrum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSpectrum

#check @TopComb.sphereHomotopySpectrum
/--
info: 'TopComb.sphereHomotopySpectrum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereHomotopySpectrum

#check @TopComb.sphere_bond_eq
/--
info: 'TopComb.sphere_bond_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphere_bond_eq

#check @TopComb.sphereClassesFun
/--
info: 'TopComb.sphereClassesFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereClassesFun

#check @TopComb.sphereClassesFun_rep
/--
info: 'TopComb.sphereClassesFun_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereClassesFun_rep

#check @TopComb.sphereClassesEquiv
/--
info: 'TopComb.sphereClassesEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereClassesEquiv

#check @TopComb.sphereClassesEquiv_rep
/--
info: 'TopComb.sphereClassesEquiv_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereClassesEquiv_rep

#check @TopComb.sphereClassesEquiv_mapHom
/--
info: 'TopComb.sphereClassesEquiv_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereClassesEquiv_mapHom

#check @TopComb.sphereClassesEquiv_suspend
/--
info: 'TopComb.sphereClassesEquiv_suspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereClassesEquiv_suspend

#check @TopComb.sphereGradedEquiv
/--
info: 'TopComb.sphereGradedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereGradedEquiv

#check @TopComb.sphereGradedEquiv_gradedMap
/--
info: 'TopComb.sphereGradedEquiv_gradedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereGradedEquiv_gradedMap

#check @TopComb.sphereGradedEquiv_gradedSuspendRight
/--
info: 'TopComb.sphereGradedEquiv_gradedSuspendRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereGradedEquiv_gradedSuspendRight

#check @TopComb.sphereGradedEquiv_gradedSuspendLeft
/--
info: 'TopComb.sphereGradedEquiv_gradedSuspendLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereGradedEquiv_gradedSuspendLeft

#check @TopComb.ComplexRep.line
/--
info: 'TopComb.ComplexRep.line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.line

#check @TopComb.ComplexRep.Iso.line
/--
info: 'TopComb.ComplexRep.Iso.line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Iso.line

#check @TopComb.ComplexRep.Iso.sum
/--
info: 'TopComb.ComplexRep.Iso.sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.Iso.sum

#check @TopComb.StableSystem
/--
info: 'TopComb.StableSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem

#check @TopComb.StableSystem.map_eq
/--
info: 'TopComb.StableSystem.map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.map_eq

#check @TopComb.StableSystem.Rel
/--
info: 'TopComb.StableSystem.Rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.Rel

#check @TopComb.StableSystem.Rel.symm
/--
info: 'TopComb.StableSystem.Rel.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.Rel.symm

#check @TopComb.StableSystem.rel_map
/--
info: 'TopComb.StableSystem.rel_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.rel_map

#check @TopComb.StableSystem.Rel.refl
/--
info: 'TopComb.StableSystem.Rel.refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.Rel.refl

#check @TopComb.StableSystem.Rel.trans
/--
info: 'TopComb.StableSystem.Rel.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.Rel.trans

#check @TopComb.StableSystem.limitSetoid
/--
info: 'TopComb.StableSystem.limitSetoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.limitSetoid

#check @TopComb.StableSystem.Limit
/--
info: 'TopComb.StableSystem.Limit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.Limit

#check @TopComb.StableSystem.cls
/--
info: 'TopComb.StableSystem.cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.cls

#check @TopComb.StableSystem.cls_eq_cls_iff
/--
info: 'TopComb.StableSystem.cls_eq_cls_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.cls_eq_cls_iff

#check @TopComb.StableSystem.cls_map
/--
info: 'TopComb.StableSystem.cls_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.cls_map

#check @TopComb.StableSystem.exists_cls_eq
/--
info: 'TopComb.StableSystem.exists_cls_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.exists_cls_eq

#check @TopComb.StableSystem.exists_cls_eq_prod
/--
info: 'TopComb.StableSystem.exists_cls_eq_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.exists_cls_eq_prod

#check @TopComb.StableSystem.exists_cls_eq₂
/--
info: 'TopComb.StableSystem.exists_cls_eq₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.exists_cls_eq₂

#check @TopComb.StableSystem.exists_cls_eq₃
/--
info: 'TopComb.StableSystem.exists_cls_eq₃' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.exists_cls_eq₃

#check @TopComb.StableSystem.exists_map_eq
/--
info: 'TopComb.StableSystem.exists_map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.exists_map_eq

#check @TopComb.StableSystem.map_eq_of_map_eq
/--
info: 'TopComb.StableSystem.map_eq_of_map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.map_eq_of_map_eq

#check @TopComb.StableSystem.lift
/--
info: 'TopComb.StableSystem.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.lift

#check @TopComb.StableSystem.lift_cls
/--
info: 'TopComb.StableSystem.lift_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.lift_cls

#check @TopComb.StableSystem.limMap
/--
info: 'TopComb.StableSystem.limMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.limMap

#check @TopComb.StableSystem.limMap_cls
/--
info: 'TopComb.StableSystem.limMap_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableSystem.limMap_cls

#check @TopComb.AdditiveSystem
/--
info: 'TopComb.AdditiveSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveSystem

#check @TopComb.AdditiveSystem.toLine
/--
info: 'TopComb.AdditiveSystem.toLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveSystem.toLine

#check @TopComb.AdditiveSystem.cls_toLine
/--
info: 'TopComb.AdditiveSystem.cls_toLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveSystem.cls_toLine

#check @TopComb.AdditiveSystem.map_line_toLine
/--
info: 'TopComb.AdditiveSystem.map_line_toLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveSystem.map_line_toLine

#check @TopComb.AdditiveSystem.cls_toLine_add_map
/--
info: 'TopComb.AdditiveSystem.cls_toLine_add_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveSystem.cls_toLine_add_map

#check @TopComb.AdditiveSystem.cls_toLine_add_congr_same
/--
info: 'TopComb.AdditiveSystem.cls_toLine_add_congr_same' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveSystem.cls_toLine_add_congr_same

#check @TopComb.AdditiveSystem.cls_toLine_add_congr
/--
info: 'TopComb.AdditiveSystem.cls_toLine_add_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveSystem.cls_toLine_add_congr

#check @TopComb.AdditiveSystem.cls_toLine_add
/--
info: 'TopComb.AdditiveSystem.cls_toLine_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveSystem.cls_toLine_add

#check @TopComb.AdditiveSystem.cls_add
/--
info: 'TopComb.AdditiveSystem.cls_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveSystem.cls_add

#check @TopComb.AdditiveSystem.map_line_zero
/--
info: 'TopComb.AdditiveSystem.map_line_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveSystem.map_line_zero

#check @TopComb.AdditiveSystem.cls_zero_eq
/--
info: 'TopComb.AdditiveSystem.cls_zero_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveSystem.cls_zero_eq

#check @TopComb.AdditiveSystem.cls_zero
/--
info: 'TopComb.AdditiveSystem.cls_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveSystem.cls_zero

#check @TopComb.AdditiveSystem.exists_neg_add
/--
info: 'TopComb.AdditiveSystem.exists_neg_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveSystem.exists_neg_add

#check @TopComb.AdditiveSystem.instAddCommGroupLimit
/--
info: 'TopComb.AdditiveSystem.instAddCommGroupLimit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveSystem.instAddCommGroupLimit

#check @TopComb.AdditiveSystem.limMap_add
/--
info: 'TopComb.AdditiveSystem.limMap_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdditiveSystem.limMap_add

#check @TopComb.MappingCone.cone_or_incl
/--
info: 'TopComb.MappingCone.cone_or_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCone.cone_or_incl

#check @TopComb.MappingCone.isOpen_lift
/--
info: 'TopComb.MappingCone.isOpen_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCone.isOpen_lift

#check @TopComb.MappingCone.exists_disjoint_incl
/--
info: 'TopComb.MappingCone.exists_disjoint_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCone.exists_disjoint_incl

#check @TopComb.MappingCone.t2Space
/--
info: 'TopComb.MappingCone.t2Space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCone.t2Space

#check @TopComb.MappingCone.compactSpace
/--
info: 'TopComb.MappingCone.compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCone.compactSpace

#check @TopComb.FixedModel.glue_toMap
/--
info: 'TopComb.FixedModel.glue_toMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.glue_toMap

#check @TopComb.FixedModel.coneMap
/--
info: 'TopComb.FixedModel.coneMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.coneMap

#check @TopComb.FixedModel.coneMap_cone
/--
info: 'TopComb.FixedModel.coneMap_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.coneMap_cone

#check @TopComb.FixedModel.coneMap_incl
/--
info: 'TopComb.FixedModel.coneMap_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.coneMap_incl

#check @TopComb.FixedModel.mem_ends_iff
/--
info: 'TopComb.FixedModel.mem_ends_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.mem_ends_iff

#check @TopComb.FixedModel.injective_coneMap
/--
info: 'TopComb.FixedModel.injective_coneMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.injective_coneMap

#check @TopComb.FixedModel.isClosedMap_coneMap
/--
info: 'TopComb.FixedModel.isClosedMap_coneMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.isClosedMap_coneMap

#check @TopComb.FixedModel.coneModel
/--
info: 'TopComb.FixedModel.coneModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.coneModel

#check @TopComb.FixedModel.toFixed
/--
info: 'TopComb.FixedModel.toFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.toFixed

#check @TopComb.FixedModel.isHomeomorph_toFixed
/--
info: 'TopComb.FixedModel.isHomeomorph_toFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedModel.isHomeomorph_toFixed

#check @TopComb.isQuotientMap_id_prodMap
/--
info: 'TopComb.isQuotientMap_id_prodMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientMap_id_prodMap

#check @TopComb.locallyCompactSpace_addBasepoint
/--
info: 'TopComb.locallyCompactSpace_addBasepoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyCompactSpace_addBasepoint

#check @TopComb.HalfSmash.isHomeomorph_smashMap
/--
info: 'TopComb.HalfSmash.isHomeomorph_smashMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.isHomeomorph_smashMap

#check @TopComb.HalfSmash.sphere
/--
info: 'TopComb.HalfSmash.sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.sphere

#check @TopComb.HalfSmash.sphere_mk
/--
info: 'TopComb.HalfSmash.sphere_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.sphere_mk

#check @TopComb.HalfSmash.isHomeomorph_sphere
/--
info: 'TopComb.HalfSmash.isHomeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.isHomeomorph_sphere

#check @TopComb.HalfSmash.coneFun
/--
info: 'TopComb.HalfSmash.coneFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.coneFun

#check @TopComb.HalfSmash.continuous_coneFun
/--
info: 'TopComb.HalfSmash.continuous_coneFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.continuous_coneFun

#check @TopComb.HalfSmash.cone
/--
info: 'TopComb.HalfSmash.cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.cone

#check @TopComb.HalfSmash.cone_mk
/--
info: 'TopComb.HalfSmash.cone_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.cone_mk

#check @TopComb.HalfSmash.isHomeomorph_cone
/--
info: 'TopComb.HalfSmash.isHomeomorph_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.isHomeomorph_cone

#check @TopComb.PointedGSpace.plusHom
/--
info: 'TopComb.PointedGSpace.plusHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.plusHom

#check @TopComb.PointedGSpace.plusHom_inl
/--
info: 'TopComb.PointedGSpace.plusHom_inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.plusHom_inl

#check @TopComb.PointedGSpace.plusHom_id
/--
info: 'TopComb.PointedGSpace.plusHom_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.plusHom_id

#check @TopComb.PointedGSpace.plusHom_comp
/--
info: 'TopComb.PointedGSpace.plusHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.plusHom_comp

#check @TopComb.PointedGSpace.continuous_prod_plus
/--
info: 'TopComb.PointedGSpace.continuous_prod_plus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.continuous_prod_plus

#check @TopComb.PointedGSpace.plusHom_homotopic
/--
info: 'TopComb.PointedGSpace.plusHom_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.plusHom_homotopic

#check @TopComb.GTopPair.plusIncl
/--
info: 'TopComb.GTopPair.plusIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.plusIncl

#check @TopComb.GTopPair.coneSpace
/--
info: 'TopComb.GTopPair.coneSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneSpace

#check @TopComb.GTopPair.quotSpace
/--
info: 'TopComb.GTopPair.quotSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.quotSpace

#check @TopComb.GTopPair.plusIncl_naturality
/--
info: 'TopComb.GTopPair.plusIncl_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.plusIncl_naturality

#check @TopComb.GTopPair.coneSpaceMap
/--
info: 'TopComb.GTopPair.coneSpaceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneSpaceMap

#check @TopComb.GTopPair.quotSpaceMap
/--
info: 'TopComb.GTopPair.quotSpaceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.quotSpaceMap

#check @TopComb.GTopPair.coneSpaceMap_id
/--
info: 'TopComb.GTopPair.coneSpaceMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneSpaceMap_id

#check @TopComb.GTopPair.coneSpaceMap_comp
/--
info: 'TopComb.GTopPair.coneSpaceMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneSpaceMap_comp

#check @TopComb.GTopPair.quotSpaceMap_id
/--
info: 'TopComb.GTopPair.quotSpaceMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.quotSpaceMap_id

#check @TopComb.GTopPair.quotSpaceMap_comp
/--
info: 'TopComb.GTopPair.quotSpaceMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.quotSpaceMap_comp

#check @TopComb.GTopPair.coneSpaceMap_homotopic
/--
info: 'TopComb.GTopPair.coneSpaceMap_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneSpaceMap_homotopic

#check @TopComb.GTopPair.coneToQuot
/--
info: 'TopComb.GTopPair.coneToQuot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneToQuot

#check @TopComb.GTopPair.coneToQuot_conePoint
/--
info: 'TopComb.GTopPair.coneToQuot_conePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneToQuot_conePoint

#check @TopComb.GTopPair.coneToQuot_inl
/--
info: 'TopComb.GTopPair.coneToQuot_inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneToQuot_inl

#check @TopComb.GTopPair.coneToQuot_naturality
/--
info: 'TopComb.GTopPair.coneToQuot_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.coneToQuot_naturality

#check @TopComb.GTopPair.exists_coneToQuot_inverse
/--
info: 'TopComb.GTopPair.exists_coneToQuot_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.exists_coneToQuot_inverse

#check @TopComb.GTopPair.plusToQuot
/--
info: 'TopComb.GTopPair.plusToQuot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.plusToQuot

#check @TopComb.GTopPair.plusToQuot_inl
/--
info: 'TopComb.GTopPair.plusToQuot_inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.plusToQuot_inl

#check @TopComb.GTopPair.plusToQuot_naturality
/--
info: 'TopComb.GTopPair.plusToQuot_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.plusToQuot_naturality

#check @TopComb.GTopPair.isIso_quotSpaceMap_withinToPair
/--
info: 'TopComb.GTopPair.isIso_quotSpaceMap_withinToPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.isIso_quotSpaceMap_withinToPair

#check @TopComb.IsPairOf
/--
info: 'TopComb.IsPairOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairOf

#check @TopComb.UnstableHomologyTheory.AbsGroup
/--
info: 'TopComb.UnstableHomologyTheory.AbsGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.AbsGroup

#check @TopComb.UnstableHomologyTheory.RelGroup
/--
info: 'TopComb.UnstableHomologyTheory.RelGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.RelGroup

#check @TopComb.UnstableHomologyTheory.relMap
/--
info: 'TopComb.UnstableHomologyTheory.relMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.relMap

#check @TopComb.UnstableHomologyTheory.absMap
/--
info: 'TopComb.UnstableHomologyTheory.absMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.absMap

#check @TopComb.UnstableHomologyTheory.relInclusion
/--
info: 'TopComb.UnstableHomologyTheory.relInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.relInclusion

#check @TopComb.UnstableHomologyTheory.relProjection
/--
info: 'TopComb.UnstableHomologyTheory.relProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.relProjection

#check @TopComb.IsPairOf.incl
/--
info: 'TopComb.IsPairOf.incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairOf.incl

#check @TopComb.IsPairOf.collapse
/--
info: 'TopComb.IsPairOf.collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairOf.collapse

#check @TopComb.UnstableHomologyTheory.bijective_ind_collapse
/--
info: 'TopComb.UnstableHomologyTheory.bijective_ind_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.bijective_ind_collapse

#check @TopComb.UnstableHomologyTheory.coneEquiv
/--
info: 'TopComb.UnstableHomologyTheory.coneEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.coneEquiv

#check @TopComb.UnstableHomologyTheory.relBoundary
/--
info: 'TopComb.UnstableHomologyTheory.relBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.relBoundary

#check @TopComb.UnstableHomologyTheory.relBoundary_coneEquiv
/--
info: 'TopComb.UnstableHomologyTheory.relBoundary_coneEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.relBoundary_coneEquiv

#check @TopComb.UnstableHomologyTheory.coneEquiv_ind_incl
/--
info: 'TopComb.UnstableHomologyTheory.coneEquiv_ind_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.coneEquiv_ind_incl

#check @TopComb.UnstableHomologyTheory.exact_relInclusion_relProjection
/--
info: 'TopComb.UnstableHomologyTheory.exact_relInclusion_relProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.exact_relInclusion_relProjection

#check @TopComb.UnstableHomologyTheory.exact_relProjection_relBoundary
/--
info: 'TopComb.UnstableHomologyTheory.exact_relProjection_relBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.exact_relProjection_relBoundary

#check @TopComb.UnstableHomologyTheory.exact_relBoundary_relInclusion
/--
info: 'TopComb.UnstableHomologyTheory.exact_relBoundary_relInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.exact_relBoundary_relInclusion

#check @TopComb.UnstableHomologyTheory.relBoundary_naturality
/--
info: 'TopComb.UnstableHomologyTheory.relBoundary_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.relBoundary_naturality

#check @TopComb.UnstableHomologyTheory.relMap_eq_of_gHomotopic
/--
info: 'TopComb.UnstableHomologyTheory.relMap_eq_of_gHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.relMap_eq_of_gHomotopic

#check @TopComb.UnstableHomologyTheory.bijective_relMap_excision
/--
info: 'TopComb.UnstableHomologyTheory.bijective_relMap_excision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.bijective_relMap_excision

#check @TopComb.UnstableHomologyTheory.Transformation.relBoundary_comm
/--
info: 'TopComb.UnstableHomologyTheory.Transformation.relBoundary_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.Transformation.relBoundary_comm

#check @TopComb.toRes_insertPoint
/--
info: 'TopComb.toRes_insertPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toRes_insertPoint

#check @TopComb.ofRes_insertPoint
/--
info: 'TopComb.ofRes_insertPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofRes_insertPoint

#check @TopComb.StableClasses.res_suspend
/--
info: 'TopComb.StableClasses.res_suspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.res_suspend

#check @TopComb.onePointIso
/--
info: 'TopComb.onePointIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointIso

#check @TopComb.onePointIso_infty
/--
info: 'TopComb.onePointIso_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointIso_infty

#check @TopComb.onePointIso_coe
/--
info: 'TopComb.onePointIso_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointIso_coe

#check @TopComb.onePointIso_smul
/--
info: 'TopComb.onePointIso_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointIso_smul

#check @TopComb.inflSphere
/--
info: 'TopComb.inflSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflSphere

#check @TopComb.inflSphereInv
/--
info: 'TopComb.inflSphereInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflSphereInv

#check @TopComb.inflSphere_mk
/--
info: 'TopComb.inflSphere_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflSphere_mk

#check @TopComb.inflSphereInv_mk
/--
info: 'TopComb.inflSphereInv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflSphereInv_mk

#check @TopComb.inflSphereInv_insertPoint
/--
info: 'TopComb.inflSphereInv_insertPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflSphereInv_insertPoint

#check @TopComb.inflSphere_insertPoint
/--
info: 'TopComb.inflSphere_insertPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflSphere_insertPoint

#check @TopComb.StableClasses.infl_suspend
/--
info: 'TopComb.StableClasses.infl_suspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.infl_suspend

#check @TopComb.inducedProjection_comp_smashInduced
/--
info: 'TopComb.inducedProjection_comp_smashInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedProjection_comp_smashInduced

#check @TopComb.StableClasses.wirthmuller_suspend
/--
info: 'TopComb.StableClasses.wirthmuller_suspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.wirthmuller_suspend

#check @TopComb.StableClasses.map_left_splitting
/--
info: 'TopComb.StableClasses.map_left_splitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.map_left_splitting

#check @TopComb.StableClasses.splitting_suspend
/--
info: 'TopComb.StableClasses.splitting_suspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.splitting_suspend

#check @TopComb.UnstableHomologyTheory.isHalfExact
/--
info: 'TopComb.UnstableHomologyTheory.isHalfExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.isHalfExact

#check @TopComb.UnstableHomologyTheory.IsAdditive
/--
info: 'TopComb.UnstableHomologyTheory.IsAdditive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.IsAdditive

#check @TopComb.UnstableHomologyTheory.isAdditive_of_finiteRetract
/--
info: 'TopComb.UnstableHomologyTheory.isAdditive_of_finiteRetract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.isAdditive_of_finiteRetract

#check @TopComb.PointedGSpace.IsConeStable
/--
info: 'TopComb.PointedGSpace.IsConeStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsConeStable

#check @TopComb.PointedGSpace.isConeStable_top
/--
info: 'TopComb.PointedGSpace.isConeStable_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isConeStable_top

#check @TopComb.PointedGSpace.IsConeStable.lineObj
/--
info: 'TopComb.PointedGSpace.IsConeStable.lineObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsConeStable.lineObj

#check @TopComb.PointedGSpace.IsConeStable.coneObj
/--
info: 'TopComb.PointedGSpace.IsConeStable.coneObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsConeStable.coneObj

#check @TopComb.PointedGSpace.IsConeStable.lineHom
/--
info: 'TopComb.PointedGSpace.IsConeStable.lineHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsConeStable.lineHom

#check @TopComb.PointedGSpace.IsConeStable.inclHom
/--
info: 'TopComb.PointedGSpace.IsConeStable.inclHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsConeStable.inclHom

#check @TopComb.PointedGSpace.IsConeStable.collapseHom
/--
info: 'TopComb.PointedGSpace.IsConeStable.collapseHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsConeStable.collapseHom

#check @TopComb.UnstableHomologyTheory.ind
/--
info: 'TopComb.UnstableHomologyTheory.ind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.ind

#check @TopComb.UnstableHomologyTheory.ind_id
/--
info: 'TopComb.UnstableHomologyTheory.ind_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.ind_id

#check @TopComb.UnstableHomologyTheory.ind_comp
/--
info: 'TopComb.UnstableHomologyTheory.ind_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.ind_comp

#check @TopComb.UnstableHomologyTheory.ind_congr
/--
info: 'TopComb.UnstableHomologyTheory.ind_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.ind_congr

#check @TopComb.UnstableHomologyTheory.indEquiv
/--
info: 'TopComb.UnstableHomologyTheory.indEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.indEquiv

#check @TopComb.UnstableHomologyTheory.ind_eq_zero
/--
info: 'TopComb.UnstableHomologyTheory.ind_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.ind_eq_zero

#check @TopComb.UnstableHomologyTheory.lineEquiv
/--
info: 'TopComb.UnstableHomologyTheory.lineEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.lineEquiv

#check @TopComb.UnstableHomologyTheory.lineEquiv_apply
/--
info: 'TopComb.UnstableHomologyTheory.lineEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.lineEquiv_apply

#check @TopComb.UnstableHomologyTheory.lineEquiv_ind
/--
info: 'TopComb.UnstableHomologyTheory.lineEquiv_ind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.lineEquiv_ind

#check @TopComb.UnstableHomologyTheory.boundary
/--
info: 'TopComb.UnstableHomologyTheory.boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.boundary

#check @TopComb.UnstableHomologyTheory.lineEquiv_boundary
/--
info: 'TopComb.UnstableHomologyTheory.lineEquiv_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.lineEquiv_boundary

#check @TopComb.UnstableHomologyTheory.exact_ind_incl
/--
info: 'TopComb.UnstableHomologyTheory.exact_ind_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.exact_ind_incl

#check @TopComb.UnstableHomologyTheory.exact_incl_boundary
/--
info: 'TopComb.UnstableHomologyTheory.exact_incl_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.exact_incl_boundary

#check @TopComb.UnstableHomologyTheory.exact_boundary_ind
/--
info: 'TopComb.UnstableHomologyTheory.exact_boundary_ind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.exact_boundary_ind

#check @TopComb.PointedGSpace.IsConeStable.coneHom
/--
info: 'TopComb.PointedGSpace.IsConeStable.coneHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsConeStable.coneHom

#check @TopComb.UnstableHomologyTheory.boundary_naturality
/--
info: 'TopComb.UnstableHomologyTheory.boundary_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.boundary_naturality

#check @TopComb.UnstableHomologyTheory.Transformation
/--
info: 'TopComb.UnstableHomologyTheory.Transformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.Transformation

#check @TopComb.UnstableHomologyTheory.Transformation.boundary_comm
/--
info: 'TopComb.UnstableHomologyTheory.Transformation.boundary_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnstableHomologyTheory.Transformation.boundary_comm

#check @TopComb.sphereFixedModel
/--
info: 'TopComb.sphereFixedModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedModel

#check @TopComb.weylSphere
/--
info: 'TopComb.weylSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylSphere

#check @TopComb.isHomeomorph_weylSphere
/--
info: 'TopComb.isHomeomorph_weylSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomeomorph_weylSphere

#check @TopComb.freeWeylMap_weylSphere
/--
info: 'TopComb.freeWeylMap_weylSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeWeylMap_weylSphere

#check @TopComb.sphereSumInv_sphereInflated
/--
info: 'TopComb.sphereSumInv_sphereInflated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSumInv_sphereInflated

#check @TopComb.sphere_proj_sphereSumInv
/--
info: 'TopComb.sphere_proj_sphereSumInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphere_proj_sphereSumInv

#check @TopComb.gradedSuspendRight_weylSplitting
/--
info: 'TopComb.gradedSuspendRight_weylSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedSuspendRight_weylSplitting

#check @TopComb.PointedEquivariantMap.homeoInv
/--
info: 'TopComb.PointedEquivariantMap.homeoInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedEquivariantMap.homeoInv

#check @TopComb.bijective_gradedMapHom
/--
info: 'TopComb.bijective_gradedMapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_gradedMapHom

#check @TopComb.weylFixedPointedMap
/--
info: 'TopComb.weylFixedPointedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylFixedPointedMap

#check @TopComb.freeWeylFunctor_id
/--
info: 'TopComb.freeWeylFunctor_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeWeylFunctor_id

#check @TopComb.freeWeylFunctor_comp
/--
info: 'TopComb.freeWeylFunctor_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeWeylFunctor_comp

#check @TopComb.freeWeylFunctor_homotopic
/--
info: 'TopComb.freeWeylFunctor_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeWeylFunctor_homotopic

#check @TopComb.weylSphere_naturality
/--
info: 'TopComb.weylSphere_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylSphere_naturality

#check @TopComb.weylCone
/--
info: 'TopComb.weylCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylCone

#check @TopComb.weylCone_comp_incl
/--
info: 'TopComb.weylCone_comp_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylCone_comp_incl

#check @TopComb.isHomeomorph_weylCone
/--
info: 'TopComb.isHomeomorph_weylCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomeomorph_weylCone

#check @TopComb.IsWeylClass
/--
info: 'TopComb.IsWeylClass' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWeylClass

#check @TopComb.weylTheory
/--
info: 'TopComb.weylTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylTheory

#check @TopComb.weylTransformation
/--
info: 'TopComb.weylTransformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylTransformation

#check @TopComb.hausdorffSpaces
/--
info: 'TopComb.hausdorffSpaces' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hausdorffSpaces

#check @TopComb.compactHausdorffSpaces
/--
info: 'TopComb.compactHausdorffSpaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactHausdorffSpaces

#check @TopComb.continuousConstSMul_line
/--
info: 'TopComb.continuousConstSMul_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousConstSMul_line

#check @TopComb.isConeStable_hausdorffSpaces
/--
info: 'TopComb.isConeStable_hausdorffSpaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConeStable_hausdorffSpaces

#check @TopComb.isConeStable_compactHausdorffSpaces
/--
info: 'TopComb.isConeStable_compactHausdorffSpaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConeStable_compactHausdorffSpaces

#check @TopComb.isWeylClass_hausdorffSpaces
/--
info: 'TopComb.isWeylClass_hausdorffSpaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isWeylClass_hausdorffSpaces

#check @TopComb.isWeylClass_compactHausdorffSpaces
/--
info: 'TopComb.isWeylClass_compactHausdorffSpaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isWeylClass_compactHausdorffSpaces

#check @TopComb.isPairOf_compactHausdorffSpaces
/--
info: 'TopComb.isPairOf_compactHausdorffSpaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPairOf_compactHausdorffSpaces
