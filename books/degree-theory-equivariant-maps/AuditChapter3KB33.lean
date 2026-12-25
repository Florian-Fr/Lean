import KushkuleyBalanov.Chapter3.CylinderZeros
import KushkuleyBalanov.Chapter3.InvolutionExample

/-! # Chapter 3: audit of Lemma 3.8 and of the example for the condition on the dimensions -/

-- KushkuleyBalanov.Chapter3.CylinderZeros

#check KushkuleyBalanov.cylinderFixed
/-- info: 'KushkuleyBalanov.cylinderFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.cylinderFixed

#check KushkuleyBalanov.cylinderAbove
/-- info: 'KushkuleyBalanov.cylinderAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.cylinderAbove

#check KushkuleyBalanov.AdaptedNeighbourhood
/-- info: 'KushkuleyBalanov.AdaptedNeighbourhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.AdaptedNeighbourhood

#check KushkuleyBalanov.SameCoefficients
/-- info: 'KushkuleyBalanov.SameCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.SameCoefficients

#check KushkuleyBalanov.ZeroSplitting
/-- info: 'KushkuleyBalanov.ZeroSplitting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.ZeroSplitting

#check KushkuleyBalanov.ZeroConditions
/-- info: 'KushkuleyBalanov.ZeroConditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.ZeroConditions

#check KushkuleyBalanov.isClosed_cylinderFixed
/-- info: 'KushkuleyBalanov.isClosed_cylinderFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isClosed_cylinderFixed

#check KushkuleyBalanov.ZeroConditions.mono
/-- info: 'KushkuleyBalanov.ZeroConditions.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.ZeroConditions.mono

#check KushkuleyBalanov.exists_adaptedNeighbourhood
/-- info: 'KushkuleyBalanov.exists_adaptedNeighbourhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_adaptedNeighbourhood

#check KushkuleyBalanov.IsStage

#check KushkuleyBalanov.mem_equalDimensionTypes_of_dimEq
/-- info: 'KushkuleyBalanov.mem_equalDimensionTypes_of_dimEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.mem_equalDimensionTypes_of_dimEq

#check KushkuleyBalanov.exists_stabilizer_smul_eq_out
/-- info: 'KushkuleyBalanov.exists_stabilizer_smul_eq_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_stabilizer_smul_eq_out

#check KushkuleyBalanov.exists_sameCoefficients
/-- info: 'KushkuleyBalanov.exists_sameCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_sameCoefficients

#check KushkuleyBalanov.zeroConditions_of_hasProductZeros
/-- info: 'KushkuleyBalanov.zeroConditions_of_hasProductZeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.zeroConditions_of_hasProductZeros

#check KushkuleyBalanov.lemma_3_8_vi
/-- info: 'KushkuleyBalanov.lemma_3_8_vi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_8_vi

#check KushkuleyBalanov.lemma_3_8
/-- info: 'KushkuleyBalanov.lemma_3_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.lemma_3_8

-- KushkuleyBalanov.Chapter3.InvolutionExample

#check KushkuleyBalanov.InvolutionExample.M
/-- info: 'KushkuleyBalanov.InvolutionExample.M' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.InvolutionExample.M

#check KushkuleyBalanov.InvolutionExample.S
/-- info: 'KushkuleyBalanov.InvolutionExample.S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.InvolutionExample.S

#check KushkuleyBalanov.InvolutionExample.isLocallyLinear
/-- info: 'KushkuleyBalanov.InvolutionExample.isLocallyLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.InvolutionExample.isLocallyLinear

#check KushkuleyBalanov.InvolutionExample.stabilizer_eq
/-- info: 'KushkuleyBalanov.InvolutionExample.stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.InvolutionExample.stabilizer_eq

#check KushkuleyBalanov.InvolutionExample.nonempty_row
/-- info: 'KushkuleyBalanov.InvolutionExample.nonempty_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.InvolutionExample.nonempty_row

#check KushkuleyBalanov.InvolutionExample.dim_target_lt_dim_source
/-- info: 'KushkuleyBalanov.InvolutionExample.dim_target_lt_dim_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.InvolutionExample.dim_target_lt_dim_source

#check KushkuleyBalanov.InvolutionExample.equalDimensionTypes_eq
/-- info: 'KushkuleyBalanov.InvolutionExample.equalDimensionTypes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.InvolutionExample.equalDimensionTypes_eq

#check KushkuleyBalanov.InvolutionExample.out_eq
/-- info: 'KushkuleyBalanov.InvolutionExample.out_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.InvolutionExample.out_eq

#check KushkuleyBalanov.InvolutionExample.isPreconnected_fixed
/-- info: 'KushkuleyBalanov.InvolutionExample.isPreconnected_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.InvolutionExample.isPreconnected_fixed

#check KushkuleyBalanov.InvolutionExample.nonempty_normalMap
/-- info: 'KushkuleyBalanov.InvolutionExample.nonempty_normalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.InvolutionExample.nonempty_normalMap

#check KushkuleyBalanov.InvolutionExample.two_dvd_fixedCosetSum
/-- info: 'KushkuleyBalanov.InvolutionExample.two_dvd_fixedCosetSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.InvolutionExample.two_dvd_fixedCosetSum

#check KushkuleyBalanov.InvolutionExample.coe_smul
/-- info: 'KushkuleyBalanov.InvolutionExample.coe_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.InvolutionExample.coe_smul

#check KushkuleyBalanov.InvolutionExample.example_3_1
/-- info: 'KushkuleyBalanov.InvolutionExample.example_3_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.InvolutionExample.example_3_1
