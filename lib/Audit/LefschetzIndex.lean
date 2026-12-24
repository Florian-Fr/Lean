module

import TopComb.EquivariantHomotopy.LefschetzIndex.PairHomology
import TopComb.EquivariantHomotopy.LefschetzIndex.RelativeCross
import TopComb.EquivariantHomotopy.LefschetzIndex.CrossExchange
import TopComb.EquivariantHomotopy.LefschetzIndex.TraceFormula
import TopComb.EquivariantHomotopy.LefschetzIndex.RetractionClass
import TopComb.EquivariantHomotopy.LefschetzIndex.SphereClass
import TopComb.EquivariantHomotopy.LefschetzIndex.DegreeFormula
import TopComb.EquivariantHomotopy.LefschetzIndex.FixedDegree
import TopComb.EquivariantHomotopy.LefschetzIndex.RetractionData
import TopComb.EquivariantHomotopy.LefschetzIndex.IndexClass
import TopComb.TransformationGroups.BorelConnecting.Boundary
import TopComb.TransformationGroups.BorelConnecting.Connecting
import TopComb.TransformationGroups.BorelConnecting.FundamentalSequence

/-! # Axiom audit of the Lefschetz–Dold index and of the Borel connecting homomorphism

Prints the definitions and results of

* `EquivariantHomotopy/LefschetzIndex/`: the Lefschetz–Hopf formula for the degree of a
  neighbourhood retraction of a compact subset of `ℝⁿ`, the index map `S^V → S^V` of an equivariant
  neighbourhood retract, its degrees on fixed point sets, and the index in `ω₀ᴳ`, after T. tom
  Dieck, *Transformation Groups*, Section II.8;
* `TransformationGroups/BorelConnecting/`: the connecting homomorphism `π₂(B W) → π₁(Z)` of the
  Borel fibration and its comparison with the one of the universal bundle, after Section I.10;

and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run
with `lake env lean -DwarningAsError=true Audit/LefschetzIndex.lean`.
-/

#check @TopComb.PairHomology.Rel
/--
info: 'TopComb.PairHomology.Rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.Rel

#check @TopComb.PairHomology.Abs
/--
info: 'TopComb.PairHomology.Abs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.Abs

#check @TopComb.PairHomology.pairMap
/--
info: 'TopComb.PairHomology.pairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.pairMap

#check @TopComb.PairHomology.restrict
/--
info: 'TopComb.PairHomology.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.restrict

#check @TopComb.PairHomology.fst_pairMap
/--
info: 'TopComb.PairHomology.fst_pairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.fst_pairMap

#check @TopComb.PairHomology.snd_pairMap
/--
info: 'TopComb.PairHomology.snd_pairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.snd_pairMap

#check @TopComb.PairHomology.pairMap_comp
/--
info: 'TopComb.PairHomology.pairMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.pairMap_comp

#check @TopComb.PairHomology.pairMap_id
/--
info: 'TopComb.PairHomology.pairMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.pairMap_id

#check @TopComb.PairHomology.map
/--
info: 'TopComb.PairHomology.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.map

#check @TopComb.PairHomology.map_map
/--
info: 'TopComb.PairHomology.map_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.map_map

#check @TopComb.PairHomology.map_congr
/--
info: 'TopComb.PairHomology.map_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.map_congr

#check @TopComb.PairHomology.map_id
/--
info: 'TopComb.PairHomology.map_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.map_id

#check @TopComb.PairHomology.map_eq_of_homotopy
/--
info: 'TopComb.PairHomology.map_eq_of_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.map_eq_of_homotopy

#check @TopComb.PairHomology.bijective_map_of_excision
/--
info: 'TopComb.PairHomology.bijective_map_of_excision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.bijective_map_of_excision

#check @TopComb.PairHomology.bijective_map_homeomorph
/--
info: 'TopComb.PairHomology.bijective_map_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.bijective_map_homeomorph

#check @TopComb.PairHomology.boundary
/--
info: 'TopComb.PairHomology.boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.boundary

#check @TopComb.PairHomology.boundary_map
/--
info: 'TopComb.PairHomology.boundary_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.boundary_map

#check @TopComb.PairHomology.ofAbs
/--
info: 'TopComb.PairHomology.ofAbs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.ofAbs

#check @TopComb.PairHomology.map_ofAbs
/--
info: 'TopComb.PairHomology.map_ofAbs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.map_ofAbs

#check @TopComb.PairHomology.exists_ofAbs_eq
/--
info: 'TopComb.PairHomology.exists_ofAbs_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.exists_ofAbs_eq

#check @TopComb.PairHomology.ofAbs_singularHomologyMap_subtypeVal
/--
info: 'TopComb.PairHomology.ofAbs_singularHomologyMap_subtypeVal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.ofAbs_singularHomologyMap_subtypeVal

#check @TopComb.PairHomology.injective_boundary
/--
info: 'TopComb.PairHomology.injective_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.injective_boundary

#check @TopComb.PairHomology.coeffMap
/--
info: 'TopComb.PairHomology.coeffMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.coeffMap

#check @TopComb.PairHomology.absCoeffMap
/--
info: 'TopComb.PairHomology.absCoeffMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.absCoeffMap

#check @TopComb.PairHomology.coeffMap_naturality
/--
info: 'TopComb.PairHomology.coeffMap_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.coeffMap_naturality

#check @TopComb.PairHomology.coeffMap_boundary
/--
info: 'TopComb.PairHomology.coeffMap_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.coeffMap_boundary

#check @TopComb.PairHomology.cross
/--
info: 'TopComb.PairHomology.cross' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.cross

#check @TopComb.PairHomology.cross_apply
/--
info: 'TopComb.PairHomology.cross_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.cross_apply

#check @TopComb.PairHomology.prodMap_mem
/--
info: 'TopComb.PairHomology.prodMap_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.prodMap_mem

#check @TopComb.PairHomology.map_cross
/--
info: 'TopComb.PairHomology.map_cross' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.map_cross

#check @TopComb.PairHomology.isSplitMono_iCycles_of_field
/--
info: 'TopComb.PairHomology.isSplitMono_iCycles_of_field' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.isSplitMono_iCycles_of_field

#check @TopComb.PairHomology.isSplitEpi_homologyπ_of_field
/--
info: 'TopComb.PairHomology.isSplitEpi_homologyπ_of_field' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.isSplitEpi_homologyπ_of_field

#check @TopComb.PairHomology.span_cross
/--
info: 'TopComb.PairHomology.span_cross' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.span_cross

#check @TopComb.PairHomology.injective_cross
/--
info: 'TopComb.PairHomology.injective_cross' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.injective_cross

#check @TopComb.PairHomology.preimageFst
/--
info: 'TopComb.PairHomology.preimageFst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.preimageFst

#check @TopComb.PairHomology.eq_of_comp_retraction
/--
info: 'TopComb.PairHomology.eq_of_comp_retraction' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.eq_of_comp_retraction

#check @TopComb.PairHomology.emptyFace
/--
info: 'TopComb.PairHomology.emptyFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.emptyFace

#check @TopComb.PairHomology.snd_leftIncl_comp_emptyFace
/--
info: 'TopComb.PairHomology.snd_leftIncl_comp_emptyFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.snd_leftIncl_comp_emptyFace

#check @TopComb.PairHomology.crossRel_comp_boundary
/--
info: 'TopComb.PairHomology.crossRel_comp_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.crossRel_comp_boundary

#check @TopComb.PairHomology.boundary_cross
/--
info: 'TopComb.PairHomology.boundary_cross' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.boundary_cross

#check @TopComb.PairHomology.crossUnit
/--
info: 'TopComb.PairHomology.crossUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.crossUnit

#check @TopComb.PairHomology.crossUnit_assoc
/--
info: 'TopComb.PairHomology.crossUnit_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.crossUnit_assoc

#check @TopComb.PairHomology.crossUnit_comm
/--
info: 'TopComb.PairHomology.crossUnit_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.crossUnit_comm

#check @TopComb.PairHomology.absCross
/--
info: 'TopComb.PairHomology.absCross' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.absCross

#check @TopComb.PairHomology.absCross_apply
/--
info: 'TopComb.PairHomology.absCross_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.absCross_apply

#check @TopComb.PairHomology.map_absCross
/--
info: 'TopComb.PairHomology.map_absCross' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.map_absCross

#check @TopComb.PairHomology.absCross_assoc
/--
info: 'TopComb.PairHomology.absCross_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.absCross_assoc

#check @TopComb.PairHomology.absCross_comm
/--
info: 'TopComb.PairHomology.absCross_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.absCross_comm

#check @TopComb.PairHomology.exchangeMap
/--
info: 'TopComb.PairHomology.exchangeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.exchangeMap

#check @TopComb.PairHomology.exchangeMap_mem
/--
info: 'TopComb.PairHomology.exchangeMap_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.exchangeMap_mem

#check @TopComb.PairHomology.absCross_exchange
/--
info: 'TopComb.PairHomology.absCross_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.absCross_exchange

#check @TopComb.PairHomology.surjective_subtypeVal_of_homotopic
/--
info: 'TopComb.PairHomology.surjective_subtypeVal_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.surjective_subtypeVal_of_homotopic

#check @TopComb.PairHomology.const_homotopic_id
/--
info: 'TopComb.PairHomology.const_homotopic_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.const_homotopic_id

#check @TopComb.PairHomology.subsingleton_rel_zero
/--
info: 'TopComb.PairHomology.subsingleton_rel_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.subsingleton_rel_zero

#check @TopComb.PairHomology.injective_boundary_preimage_fst
/--
info: 'TopComb.PairHomology.injective_boundary_preimage_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.injective_boundary_preimage_fst

#check @TopComb.PairHomology.cross_exchange
/--
info: 'TopComb.PairHomology.cross_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.cross_exchange

#check @TopComb.PairHomology.diff
/--
info: 'TopComb.PairHomology.diff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.diff

#check @TopComb.PairHomology.diff_mem
/--
info: 'TopComb.PairHomology.diff_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.diff_mem

#check @TopComb.PairHomology.slantMap
/--
info: 'TopComb.PairHomology.slantMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.slantMap

#check @TopComb.PairHomology.slantMap_mem
/--
info: 'TopComb.PairHomology.slantMap_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.slantMap_mem

#check @TopComb.PairHomology.map_slantMap_cross
/--
info: 'TopComb.PairHomology.map_slantMap_cross' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.map_slantMap_cross

#check @TopComb.PairHomology.exists_divide
/--
info: 'TopComb.PairHomology.exists_divide' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.exists_divide

#check @TopComb.PairHomology.divide
/--
info: 'TopComb.PairHomology.divide' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.divide

#check @TopComb.PairHomology.divide_cross
/--
info: 'TopComb.PairHomology.divide_cross' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.divide_cross

#check @TopComb.PairHomology.slant
/--
info: 'TopComb.PairHomology.slant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.slant

#check @TopComb.PairHomology.slant_apply
/--
info: 'TopComb.PairHomology.slant_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.slant_apply

#check @TopComb.PairHomology.slant_cross_of_ne
/--
info: 'TopComb.PairHomology.slant_cross_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.slant_cross_of_ne

#check @TopComb.PairHomology.slant_cross_self
/--
info: 'TopComb.PairHomology.slant_cross_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.slant_cross_self

#check @TopComb.PairHomology.map_diff_eq_sum_trace
/--
info: 'TopComb.PairHomology.map_diff_eq_sum_trace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.map_diff_eq_sum_trace

#check @TopComb.PairHomology.subsingleton_of_slant_eq
/--
info: 'TopComb.PairHomology.subsingleton_of_slant_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.subsingleton_of_slant_eq

#check @TopComb.PairHomology.graphMap
/--
info: 'TopComb.PairHomology.graphMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.graphMap

#check @TopComb.PairHomology.graphMap_mem
/--
info: 'TopComb.PairHomology.graphMap_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.graphMap_mem

#check @TopComb.PairHomology.subRetraction
/--
info: 'TopComb.PairHomology.subRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.subRetraction

#check @TopComb.PairHomology.subRetraction_mem
/--
info: 'TopComb.PairHomology.subRetraction_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.subRetraction_mem

#check @TopComb.PairHomology.shearRetraction
/--
info: 'TopComb.PairHomology.shearRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.shearRetraction

#check @TopComb.PairHomology.shearSecond
/--
info: 'TopComb.PairHomology.shearSecond' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.shearSecond

#check @TopComb.PairHomology.offDiag
/--
info: 'TopComb.PairHomology.offDiag' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.offDiag

#check @TopComb.PairHomology.shearRetraction_mem
/--
info: 'TopComb.PairHomology.shearRetraction_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.shearRetraction_mem

#check @TopComb.PairHomology.shearSecond_mem
/--
info: 'TopComb.PairHomology.shearSecond_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.shearSecond_mem

#check @TopComb.PairHomology.map_shearRetraction
/--
info: 'TopComb.PairHomology.map_shearRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.map_shearRetraction

#check @TopComb.PairHomology.shear
/--
info: 'TopComb.PairHomology.shear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.shear

#check @TopComb.PairHomology.shear_mem
/--
info: 'TopComb.PairHomology.shear_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.shear_mem

#check @TopComb.PairHomology.id_mem_compl_zero
/--
info: 'TopComb.PairHomology.id_mem_compl_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.id_mem_compl_zero

#check @TopComb.PairHomology.map_shear
/--
info: 'TopComb.PairHomology.map_shear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.map_shear

#check @TopComb.PairHomology.subtypeVal_mem
/--
info: 'TopComb.PairHomology.subtypeVal_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.subtypeVal_mem

#check @TopComb.PairHomology.id_mem_compl
/--
info: 'TopComb.PairHomology.id_mem_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.id_mem_compl

#check @TopComb.PairHomology.IsLocalization
/--
info: 'TopComb.PairHomology.IsLocalization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.IsLocalization

#check @TopComb.PairHomology.exists_isLocalization
/--
info: 'TopComb.PairHomology.exists_isLocalization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.exists_isLocalization

#check @TopComb.PairHomology.map_slantMap_retractionClass
/--
info: 'TopComb.PairHomology.map_slantMap_retractionClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.map_slantMap_retractionClass

#check @TopComb.PairHomology.slant_retractionClass
/--
info: 'TopComb.PairHomology.slant_retractionClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.slant_retractionClass

#check @TopComb.PairHomology.map_subRetraction_eq
/--
info: 'TopComb.PairHomology.map_subRetraction_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.map_subRetraction_eq

#check @TopComb.PairHomology.subsingleton_abs_of_retraction
/--
info: 'TopComb.PairHomology.subsingleton_abs_of_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.subsingleton_abs_of_retraction

#check @TopComb.PairHomology.subsingleton_rel_compl_zero
/--
info: 'TopComb.PairHomology.subsingleton_rel_compl_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.subsingleton_rel_compl_zero

#check @TopComb.PairHomology.exists_generator
/--
info: 'TopComb.PairHomology.exists_generator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.exists_generator

#check @TopComb.PairHomology.bijective_map_id_closedBall
/--
info: 'TopComb.PairHomology.bijective_map_id_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.bijective_map_id_closedBall

#check @TopComb.PairHomology.coeMap
/--
info: 'TopComb.PairHomology.coeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.coeMap

#check @TopComb.PairHomology.coeMap_mem
/--
info: 'TopComb.PairHomology.coeMap_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.coeMap_mem

#check @TopComb.PairHomology.bijective_map_coe
/--
info: 'TopComb.PairHomology.bijective_map_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.bijective_map_coe

#check @TopComb.PairHomology.contractibleSpace_onePoint_compl
/--
info: 'TopComb.PairHomology.contractibleSpace_onePoint_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.contractibleSpace_onePoint_compl

#check @TopComb.PairHomology.bijective_ofAbs_onePoint
/--
info: 'TopComb.PairHomology.bijective_ofAbs_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.bijective_ofAbs_onePoint

#check @TopComb.PairHomology.exists_extendScalars_int
/--
info: 'TopComb.PairHomology.exists_extendScalars_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.exists_extendScalars_int

#check @TopComb.PairHomology.singularHomologyMap_rat_of_int
/--
info: 'TopComb.PairHomology.singularHomologyMap_rat_of_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.singularHomologyMap_rat_of_int

#check @TopComb.PairHomology.singularHomologyMap_onePoint
/--
info: 'TopComb.PairHomology.singularHomologyMap_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairHomology.singularHomologyMap_onePoint

#check @TopComb.isENR_of_neighborhoodRetraction
/--
info: 'TopComb.isENR_of_neighborhoodRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isENR_of_neighborhoodRetraction

#check @TopComb.selfMapDegree_eq_lefschetzNumber
/--
info: 'TopComb.selfMapDegree_eq_lefschetzNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.selfMapDegree_eq_lefschetzNumber

#check @TopComb.IsENR.lefschetzNumber_id_eq_eulerChar
/--
info: 'TopComb.IsENR.lefschetzNumber_id_eq_eulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.lefschetzNumber_id_eq_eulerChar

#check @TopComb.selfMapDegree_eq_eulerChar
/--
info: 'TopComb.selfMapDegree_eq_eulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.selfMapDegree_eq_eulerChar

#check @TopComb.sphereFixedDegree_eq_eulerChar
/--
info: 'TopComb.sphereFixedDegree_eq_eulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_eq_eulerChar

#check @TopComb.RetractionData
/--
info: 'TopComb.RetractionData' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData

#check @TopComb.RetractionData.injective_incl
/--
info: 'TopComb.RetractionData.injective_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.injective_incl

#check @TopComb.RetractionData.shift
/--
info: 'TopComb.RetractionData.shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.shift

#check @TopComb.RetractionData.continuous_shift
/--
info: 'TopComb.RetractionData.continuous_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.continuous_shift

#check @TopComb.RetractionData.shift_smul
/--
info: 'TopComb.RetractionData.shift_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.shift_smul

#check @TopComb.RetractionData.isCompact_preimage_shift
/--
info: 'TopComb.RetractionData.isCompact_preimage_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.isCompact_preimage_shift

#check @TopComb.RetractionData.indexFun
/--
info: 'TopComb.RetractionData.indexFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.indexFun

#check @TopComb.RetractionData.indexFun_of_mem
/--
info: 'TopComb.RetractionData.indexFun_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.indexFun_of_mem

#check @TopComb.RetractionData.indexFun_of_notMem
/--
info: 'TopComb.RetractionData.indexFun_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.indexFun_of_notMem

#check @TopComb.RetractionData.preimage_indexFun
/--
info: 'TopComb.RetractionData.preimage_indexFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.preimage_indexFun

#check @TopComb.RetractionData.continuous_indexFun
/--
info: 'TopComb.RetractionData.continuous_indexFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.continuous_indexFun

#check @TopComb.RetractionData.indexFun_smul
/--
info: 'TopComb.RetractionData.indexFun_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.indexFun_smul

#check @TopComb.RetractionData.indexMap
/--
info: 'TopComb.RetractionData.indexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.indexMap

#check @TopComb.RetractionData.eulerChar_range
/--
info: 'TopComb.RetractionData.eulerChar_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.eulerChar_range

#check @TopComb.RetractionData.retrFun
/--
info: 'TopComb.RetractionData.retrFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.retrFun

#check @TopComb.RetractionData.retrFun_of_mem
/--
info: 'TopComb.RetractionData.retrFun_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.retrFun_of_mem

#check @TopComb.RetractionData.continuousOn_retrFun
/--
info: 'TopComb.RetractionData.continuousOn_retrFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.continuousOn_retrFun

#check @TopComb.RetractionData.retrFun_smul
/--
info: 'TopComb.RetractionData.retrFun_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.retrFun_smul

#check @TopComb.RetractionData.retrFun_incl
/--
info: 'TopComb.RetractionData.retrFun_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.retrFun_incl

#check @TopComb.RetractionData.shiftFun
/--
info: 'TopComb.RetractionData.shiftFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.shiftFun

#check @TopComb.RetractionData.shiftFun_of_mem
/--
info: 'TopComb.RetractionData.shiftFun_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.shiftFun_of_mem

#check @TopComb.RetractionData.continuousOn_shiftFun
/--
info: 'TopComb.RetractionData.continuousOn_shiftFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.continuousOn_shiftFun

#check @TopComb.RetractionData.mem_range_of_eq_retrFun
/--
info: 'TopComb.RetractionData.mem_range_of_eq_retrFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.mem_range_of_eq_retrFun

#check @TopComb.RetractionData.segment_ne_zero
/--
info: 'TopComb.RetractionData.segment_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.segment_ne_zero

#check @TopComb.RetractionData.mem_range_of_indexFun_eq_zero
/--
info: 'TopComb.RetractionData.mem_range_of_indexFun_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.mem_range_of_indexFun_eq_zero

#check @TopComb.RetractionData.sphereFixedDegree_indexMap
/--
info: 'TopComb.RetractionData.sphereFixedDegree_indexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.sphereFixedDegree_indexMap

#check @TopComb.RetractionData.stemDegree_indexMap
/--
info: 'TopComb.RetractionData.stemDegree_indexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.stemDegree_indexMap

#check @TopComb.boundaryFun
/--
info: 'TopComb.boundaryFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundaryFun

#check @TopComb.boundaryFun_nonneg
/--
info: 'TopComb.boundaryFun_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundaryFun_nonneg

#check @TopComb.continuousOn_boundaryFun
/--
info: 'TopComb.continuousOn_boundaryFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_boundaryFun

#check @TopComb.exists_isCompact_boundaryFun_le
/--
info: 'TopComb.exists_isCompact_boundaryFun_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isCompact_boundaryFun_le

#check @TopComb.exists_scale
/--
info: 'TopComb.exists_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_scale

#check @TopComb.exists_retractionData_of_real
/--
info: 'TopComb.exists_retractionData_of_real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_retractionData_of_real

#check @TopComb.exists_retractionData
/--
info: 'TopComb.exists_retractionData' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_retractionData

#check @TopComb.stemClass_indexMap_eq_iff
/--
info: 'TopComb.stemClass_indexMap_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_indexMap_eq_iff

#check @TopComb.stemClass_indexMap_eq
/--
info: 'TopComb.stemClass_indexMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_indexMap_eq

#check @TopComb.lefschetzDoldIndex
/--
info: 'TopComb.lefschetzDoldIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lefschetzDoldIndex

#check @TopComb.lefschetzDoldIndex_eq
/--
info: 'TopComb.lefschetzDoldIndex_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lefschetzDoldIndex_eq

#check @TopComb.stemDegree_lefschetzDoldIndex
/--
info: 'TopComb.stemDegree_lefschetzDoldIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_lefschetzDoldIndex

#check @TopComb.lefschetzDoldIndex_eq_iff
/--
info: 'TopComb.lefschetzDoldIndex_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lefschetzDoldIndex_eq_iff

#check @TopComb.lefschetzDoldIndex_eq_of_gHomotopyEquivalent
/--
info: 'TopComb.lefschetzDoldIndex_eq_of_gHomotopyEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lefschetzDoldIndex_eq_of_gHomotopyEquivalent

#check @TopComb.lefschetzDoldIndex_eq_retractStemEquiv
/--
info: 'TopComb.lefschetzDoldIndex_eq_retractStemEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lefschetzDoldIndex_eq_retractStemEquiv

#check @TopComb.OrbitLoops.homotopyGroup_map_inv
/--
info: 'TopComb.OrbitLoops.homotopyGroup_map_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.homotopyGroup_map_inv

#check @TopComb.OrbitLoops.joinHomeomorphBorel
/--
info: 'TopComb.OrbitLoops.joinHomeomorphBorel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.joinHomeomorphBorel

#check @TopComb.OrbitLoops.proj_fibration
/--
info: 'TopComb.OrbitLoops.proj_fibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.proj_fibration

#check @TopComb.OrbitLoops.orbitHomeomorph
/--
info: 'TopComb.OrbitLoops.orbitHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.orbitHomeomorph

#check @TopComb.OrbitLoops.orbitHomeomorph_apply
/--
info: 'TopComb.OrbitLoops.orbitHomeomorph_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.orbitHomeomorph_apply

#check @TopComb.OrbitLoops.bundleHom
/--
info: 'TopComb.OrbitLoops.bundleHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.bundleHom

#check @TopComb.OrbitLoops.projHom
/--
info: 'TopComb.OrbitLoops.projHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.projHom

#check @TopComb.OrbitLoops.serre_bundle
/--
info: 'TopComb.OrbitLoops.serre_bundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.serre_bundle

#check @TopComb.OrbitLoops.serre_proj
/--
info: 'TopComb.OrbitLoops.serre_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.serre_proj

#check @TopComb.OrbitLoops.borelBoundary
/--
info: 'TopComb.OrbitLoops.borelBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.borelBoundary

#check @TopComb.OrbitLoops.universalBoundary
/--
info: 'TopComb.OrbitLoops.universalBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.universalBoundary

#check @TopComb.OrbitLoops.borelBoundary_apply
/--
info: 'TopComb.OrbitLoops.borelBoundary_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.borelBoundary_apply

#check @TopComb.OrbitLoops.universalBoundary_apply
/--
info: 'TopComb.OrbitLoops.universalBoundary_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.universalBoundary_apply

#check @TopComb.OrbitLoops.orbitMap
/--
info: 'TopComb.OrbitLoops.orbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.orbitMap

#check @TopComb.OrbitLoops.orbitMap_one
/--
info: 'TopComb.OrbitLoops.orbitMap_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.orbitMap_one

#check @TopComb.OrbitLoops.borelBoundary_eq_map_inv
/--
info: 'TopComb.OrbitLoops.borelBoundary_eq_map_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.borelBoundary_eq_map_inv

#check @TopComb.OrbitLoops.bijective_universalBoundary
/--
info: 'TopComb.OrbitLoops.bijective_universalBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.bijective_universalBoundary

#check @TopComb.OrbitLoops.mem_range_borelBoundary_iff
/--
info: 'TopComb.OrbitLoops.mem_range_borelBoundary_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.mem_range_borelBoundary_iff

#check @TopComb.OrbitLoops.pi1MulEquiv_map
/--
info: 'TopComb.OrbitLoops.pi1MulEquiv_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.pi1MulEquiv_map

#check @TopComb.OrbitLoops.pi2Equiv
/--
info: 'TopComb.OrbitLoops.pi2Equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.pi2Equiv

#check @TopComb.OrbitLoops.connecting
/--
info: 'TopComb.OrbitLoops.connecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.connecting

#check @TopComb.OrbitLoops.groupConnecting
/--
info: 'TopComb.OrbitLoops.groupConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.groupConnecting

#check @TopComb.OrbitLoops.connecting_eq
/--
info: 'TopComb.OrbitLoops.connecting_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.connecting_eq

#check @TopComb.OrbitLoops.isBoundaryLift_of_square
/--
info: 'TopComb.OrbitLoops.isBoundaryLift_of_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.isBoundaryLift_of_square

#check @TopComb.OrbitLoops.connecting_mk
/--
info: 'TopComb.OrbitLoops.connecting_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.connecting_mk

#check @TopComb.OrbitLoops.groupConnecting_mk
/--
info: 'TopComb.OrbitLoops.groupConnecting_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.groupConnecting_mk

#check @TopComb.FundamentalOrbit.BasePi2
/--
info: 'TopComb.FundamentalOrbit.BasePi2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.BasePi2

#check @TopComb.FundamentalOrbit.borelConnecting
/--
info: 'TopComb.FundamentalOrbit.borelConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.borelConnecting

#check @TopComb.FundamentalOrbit.unopLoops
/--
info: 'TopComb.FundamentalOrbit.unopLoops' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.unopLoops

#check @TopComb.FundamentalOrbit.unopLoops_apply
/--
info: 'TopComb.FundamentalOrbit.unopLoops_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.unopLoops_apply

#check @TopComb.FundamentalOrbit.groupConnecting
/--
info: 'TopComb.FundamentalOrbit.groupConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.groupConnecting

#check @TopComb.FundamentalOrbit.groupConnecting_mk
/--
info: 'TopComb.FundamentalOrbit.groupConnecting_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.groupConnecting_mk

#check @TopComb.FundamentalOrbit.borelConnecting_eq
/--
info: 'TopComb.FundamentalOrbit.borelConnecting_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.borelConnecting_eq

#check @TopComb.FundamentalOrbit.pi2Equiv
/--
info: 'TopComb.FundamentalOrbit.pi2Equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.pi2Equiv

#check @TopComb.FundamentalOrbit.groupConnecting_pi2Equiv
/--
info: 'TopComb.FundamentalOrbit.groupConnecting_pi2Equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.groupConnecting_pi2Equiv

#check @TopComb.FundamentalOrbit.compare_connecting
/--
info: 'TopComb.FundamentalOrbit.compare_connecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.compare_connecting

#check @TopComb.FundamentalOrbit.exact_borelConnecting
/--
info: 'TopComb.FundamentalOrbit.exact_borelConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.exact_borelConnecting

#check @TopComb.FundamentalOrbit.exact_includeFibre
/--
info: 'TopComb.FundamentalOrbit.exact_includeFibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.exact_includeFibre

#check @TopComb.FundamentalOrbit.surjective_map_bundle
/--
info: 'TopComb.FundamentalOrbit.surjective_map_bundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.surjective_map_bundle
