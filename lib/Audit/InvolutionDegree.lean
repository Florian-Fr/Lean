module

import TopComb.Index.InvolutionDegree.IntegralDegree
import TopComb.Index.InvolutionDegree.ProjectiveExample

/-! Degrees modulo two of equivariant maps of closed manifolds with smooth involutions: each
`#print axioms` is guarded to list only Lean's three standard axioms. -/

#check @TopComb.InvolutionDegree.degreeModTwo
/--
info: 'TopComb.InvolutionDegree.degreeModTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.degreeModTwo

#check @TopComb.InvolutionDegree.IsFundamental
/--
info: 'TopComb.InvolutionDegree.IsFundamental' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.IsFundamental

#check @TopComb.InvolutionDegree.IsTransfer
/--
info: 'TopComb.InvolutionDegree.IsTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.IsTransfer

#check @TopComb.InvolutionDegree.SmithComplex.exists_tower
/--
info: 'TopComb.InvolutionDegree.SmithComplex.exists_tower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.SmithComplex.exists_tower

#check @TopComb.InvolutionDegree.exists_isTransfer
/--
info: 'TopComb.InvolutionDegree.exists_isTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.exists_isTransfer

#check @TopComb.InvolutionDegree.IsTransfer.map
/--
info: 'TopComb.InvolutionDegree.IsTransfer.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.IsTransfer.map

#check @TopComb.InvolutionDegree.IsTransfer.unique
/--
info: 'TopComb.InvolutionDegree.IsTransfer.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.IsTransfer.unique

#check @TopComb.InvolutionDegree.vanishes_of_contMDiff
/--
info: 'TopComb.InvolutionDegree.vanishes_of_contMDiff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.vanishes_of_contMDiff

#check @TopComb.InvolutionDegree.exists_linearChart
/--
info: 'TopComb.InvolutionDegree.exists_linearChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.exists_linearChart

#check @TopComb.InvolutionDegree.exists_collapse
/--
info: 'TopComb.InvolutionDegree.exists_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.exists_collapse

#check @TopComb.InvolutionDegree.IsTransfer.ne_sum
/--
info: 'TopComb.InvolutionDegree.IsTransfer.ne_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.IsTransfer.ne_sum

#check @TopComb.InvolutionDegree.exists_isTransfer_sphere
/--
info: 'TopComb.InvolutionDegree.exists_isTransfer_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.exists_isTransfer_sphere

#check @TopComb.InvolutionDegree.hmap_eq_degreeModTwo_smul
/--
info: 'TopComb.InvolutionDegree.hmap_eq_degreeModTwo_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.hmap_eq_degreeModTwo_smul

#check @TopComb.InvolutionDegree.exists_isFundamental
/--
info: 'TopComb.InvolutionDegree.exists_isFundamental' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.exists_isFundamental

#check @TopComb.InvolutionDegree.exists_eq_sum_fibers
/--
info: 'TopComb.InvolutionDegree.exists_eq_sum_fibers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.exists_eq_sum_fibers

#check @TopComb.InvolutionDegree.exists_dimension
/--
info: 'TopComb.InvolutionDegree.exists_dimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.exists_dimension

#check @TopComb.InvolutionDegree.finite_connectedComponents_fix
/--
info: 'TopComb.InvolutionDegree.finite_connectedComponents_fix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.finite_connectedComponents_fix

#check @TopComb.InvolutionDegree.coveringDim_component
/--
info: 'TopComb.InvolutionDegree.coveringDim_component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.coveringDim_component

#check @TopComb.InvolutionDegree.degreeModTwo_eq_sum
/--
info: 'TopComb.InvolutionDegree.degreeModTwo_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.degreeModTwo_eq_sum

#check @TopComb.InvolutionDegree.reduction
/--
info: 'TopComb.InvolutionDegree.reduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.reduction

#check @TopComb.InvolutionDegree.isFundamental_reduction
/--
info: 'TopComb.InvolutionDegree.isFundamental_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.isFundamental_reduction

#check @TopComb.InvolutionDegree.degreeModTwo_eq_degree
/--
info: 'TopComb.InvolutionDegree.degreeModTwo_eq_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.degreeModTwo_eq_degree

#check @TopComb.InvolutionDegree.degree_eq_sum_degreeModTwo
/--
info: 'TopComb.InvolutionDegree.degree_eq_sum_degreeModTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.degree_eq_sum_degreeModTwo

#check @TopComb.InvolutionDegree.degree_eq_sum_degree
/--
info: 'TopComb.InvolutionDegree.degree_eq_sum_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.degree_eq_sum_degree

#check @TopComb.InvolutionDegree.ProjectiveExample.sourceMap
/--
info: 'TopComb.InvolutionDegree.ProjectiveExample.sourceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.ProjectiveExample.sourceMap

#check @TopComb.InvolutionDegree.ProjectiveExample.targetMap
/--
info: 'TopComb.InvolutionDegree.ProjectiveExample.targetMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.ProjectiveExample.targetMap

#check @TopComb.InvolutionDegree.ProjectiveExample.contMDiff_sourceMap
/--
info: 'TopComb.InvolutionDegree.ProjectiveExample.contMDiff_sourceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.ProjectiveExample.contMDiff_sourceMap

#check @TopComb.InvolutionDegree.ProjectiveExample.contMDiff_targetMap
/--
info: 'TopComb.InvolutionDegree.ProjectiveExample.contMDiff_targetMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.ProjectiveExample.contMDiff_targetMap

#check @TopComb.InvolutionDegree.ProjectiveExample.oddMap_sourceMap
/--
info: 'TopComb.InvolutionDegree.ProjectiveExample.oddMap_sourceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.ProjectiveExample.oddMap_sourceMap

#check @TopComb.InvolutionDegree.ProjectiveExample.degreeModTwo_oddMap
/--
info: 'TopComb.InvolutionDegree.ProjectiveExample.degreeModTwo_oddMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.ProjectiveExample.degreeModTwo_oddMap

#check @TopComb.InvolutionDegree.ProjectiveExample.isLocallyEuclideanAt_fix_sourceMap
/--
info: 'TopComb.InvolutionDegree.ProjectiveExample.isLocallyEuclideanAt_fix_sourceMap' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.ProjectiveExample.isLocallyEuclideanAt_fix_sourceMap

#check @TopComb.InvolutionDegree.ProjectiveExample.not_exists_coefficients
/--
info: 'TopComb.InvolutionDegree.ProjectiveExample.not_exists_coefficients' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionDegree.ProjectiveExample.not_exists_coefficients
