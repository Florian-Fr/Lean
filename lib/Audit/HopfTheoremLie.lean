module

import TopComb.GCW.HopfTheoremLie.Classification
import TopComb.GCW.HopfTheoremLie.CongruenceAssumptions
import TopComb.GCW.HopfTheoremLie.DegreeCongruences
import TopComb.GCW.HopfTheoremLie.DegreeFunction
import TopComb.GCW.HopfTheoremLie.Families
import TopComb.GCW.HopfTheoremLie.FiniteGroups
import TopComb.GCW.HopfTheoremLie.Gluing
import TopComb.GCW.HopfTheoremLie.OrbitStep
import TopComb.GCW.HopfTheoremLie.SuspensionDegrees
import TopComb.GCW.HopfTheoremLie.TopologicalDimension
import TopComb.GCW.HopfTheoremLie.UnitriangularCongruences
import TopComb.GCW.HopfTheoremLie.WeylFixedPoints
import TopComb.GCW.HopfTheoremLie.WeylHomotopies
import TopComb.GCW.HopfTheoremLie.WeylPair
import TopComb.GCW.HopfTheoremLie.WeylRestriction

/-! # Axiom audit: the equivariant Hopf theorem for compact Lie groups

Prints the main definitions and results of `GCW/HopfTheoremLie/` (the theorem of Hopf for complexes
of a compact Lie group, the degree function, the image of the degree homomorphism and the
congruences between the degrees), after T. tom Dieck, *Transformation Groups*, Section II.4, and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run
with
`lake env lean -DwarningAsError=true Audit/HopfTheoremLie.lean`.
-/

#check @TopComb.weylSupport
/--
info: 'TopComb.weylSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylSupport

#check @TopComb.degreeSupport
/--
info: 'TopComb.degreeSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeSupport

#check @TopComb.finite_normalizerQuotient_mapConjSubgroup
/--
info: 'TopComb.finite_normalizerQuotient_mapConjSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_normalizerQuotient_mapConjSubgroup

#check @TopComb.conj_mem_weylSupport
/--
info: 'TopComb.conj_mem_weylSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conj_mem_weylSupport

#check @TopComb.conj_mem_degreeSupport
/--
info: 'TopComb.conj_mem_degreeSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conj_mem_degreeSupport

#check @TopComb.CellHopfAssumptions
/--
info: 'TopComb.CellHopfAssumptions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellHopfAssumptions

#check @TopComb.CellHopfAssumptions.nonempty_target
/--
info: 'TopComb.CellHopfAssumptions.nonempty_target' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellHopfAssumptions.nonempty_target

#check @TopComb.CellHopfAssumptions.nonempty_orientation
/--
info: 'TopComb.CellHopfAssumptions.nonempty_orientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellHopfAssumptions.nonempty_orientation

#check @TopComb.CellHopfAssumptions.exists_extension
/--
info: 'TopComb.CellHopfAssumptions.exists_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellHopfAssumptions.exists_extension

#check @TopComb.CellHopfAssumptions.nonempty_gHomotopySet
/--
info: 'TopComb.CellHopfAssumptions.nonempty_gHomotopySet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellHopfAssumptions.nonempty_gHomotopySet

#check @TopComb.CellHopfAssumptions.orbit
/--
info: 'TopComb.CellHopfAssumptions.orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellHopfAssumptions.orbit

#check @TopComb.CellHopfAssumptions.exists_degree_eq_of_family
/--
info: 'TopComb.CellHopfAssumptions.exists_degree_eq_of_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellHopfAssumptions.exists_degree_eq_of_family

#check @TopComb.CellHopfAssumptions.exists_degree_eq
/--
info: 'TopComb.CellHopfAssumptions.exists_degree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellHopfAssumptions.exists_degree_eq

#check @TopComb.CellHopfAssumptions.degree_modEq
/--
info: 'TopComb.CellHopfAssumptions.degree_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellHopfAssumptions.degree_modEq

#check @TopComb.CellHopfAssumptions.degree_modEq_of_isGHomotopyOn
/--
info: 'TopComb.CellHopfAssumptions.degree_modEq_of_isGHomotopyOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellHopfAssumptions.degree_modEq_of_isGHomotopyOn

#check @TopComb.IsGHomotopyOn.mono
/--
info: 'TopComb.IsGHomotopyOn.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGHomotopyOn.mono

#check @TopComb.CellHopfAssumptions.exists_isGHomotopyOn
/--
info: 'TopComb.CellHopfAssumptions.exists_isGHomotopyOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellHopfAssumptions.exists_isGHomotopyOn

#check @TopComb.CellHopfAssumptions.isGHomotopic_iff
/--
info: 'TopComb.CellHopfAssumptions.isGHomotopic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellHopfAssumptions.isGHomotopic_iff

#check @TopComb.CellHopfAssumptions.isGHomotopic_of_weylSupport_eq_empty
/--
info: 'TopComb.CellHopfAssumptions.isGHomotopic_of_weylSupport_eq_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellHopfAssumptions.isGHomotopic_of_weylSupport_eq_empty

#check @TopComb.subsingleton_homotopyGroup_of_homeomorph
/--
info: 'TopComb.subsingleton_homotopyGroup_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_homotopyGroup_of_homeomorph

#check @TopComb.nonempty_homotopyGroup_mulEquiv_of_homeomorph
/--
info: 'TopComb.nonempty_homotopyGroup_mulEquiv_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyGroup_mulEquiv_of_homeomorph

#check @TopComb.integralPullback_symm_comp
/--
info: 'TopComb.integralPullback_symm_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPullback_symm_comp

#check @TopComb.pullbackEquiv
/--
info: 'TopComb.pullbackEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullbackEquiv

#check @TopComb.exists_behaviour_congr
/--
info: 'TopComb.exists_behaviour_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_behaviour_congr

#check @TopComb.LieCongruenceAssumptions
/--
info: 'TopComb.LieCongruenceAssumptions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions

#check @TopComb.LieCongruenceAssumptions.base_mem
/--
info: 'TopComb.LieCongruenceAssumptions.base_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.base_mem

#check @TopComb.LieCongruenceAssumptions.exists_isotropy_ge
/--
info: 'TopComb.LieCongruenceAssumptions.exists_isotropy_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.exists_isotropy_ge

#check @TopComb.LieCongruenceAssumptions.le_of_orientation
/--
info: 'TopComb.LieCongruenceAssumptions.le_of_orientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.le_of_orientation

#check @TopComb.LieCongruenceAssumptions.dim_eq
/--
info: 'TopComb.LieCongruenceAssumptions.dim_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.dim_eq

#check @TopComb.LieCongruenceAssumptions.dim_conj
/--
info: 'TopComb.LieCongruenceAssumptions.dim_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.dim_conj

#check @TopComb.LieCongruenceAssumptions.two_le
/--
info: 'TopComb.LieCongruenceAssumptions.two_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.two_le

#check @TopComb.LieCongruenceAssumptions.mem_degreeSupport
/--
info: 'TopComb.LieCongruenceAssumptions.mem_degreeSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.mem_degreeSupport

#check @TopComb.LieCongruenceAssumptions.degreeSupport_eq
/--
info: 'TopComb.LieCongruenceAssumptions.degreeSupport_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.degreeSupport_eq

#check @TopComb.LieCongruenceAssumptions.lieHopfAssumptions
/--
info: 'TopComb.LieCongruenceAssumptions.lieHopfAssumptions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.lieHopfAssumptions

#check @TopComb.LieCongruenceAssumptions.nonempty_target
/--
info: 'TopComb.LieCongruenceAssumptions.nonempty_target' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.nonempty_target

#check @TopComb.LieCongruenceAssumptions.suspensionHopf
/--
info: 'TopComb.LieCongruenceAssumptions.suspensionHopf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.suspensionHopf

#check @TopComb.LieCongruenceAssumptions.congruenceAssumptions
/--
info: 'TopComb.LieCongruenceAssumptions.congruenceAssumptions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.congruenceAssumptions

#check @TopComb.exists_isUnit_mapDegree_eq
/--
info: 'TopComb.exists_isUnit_mapDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isUnit_mapDegree_eq

#check @TopComb.exists_isUnit_degree_eq_of_eq
/--
info: 'TopComb.exists_isUnit_degree_eq_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isUnit_degree_eq_of_eq

#check @TopComb.exists_degree_eq_mul
/--
info: 'TopComb.exists_degree_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_degree_eq_mul

#check @TopComb.exists_isUnit_degree_conj
/--
info: 'TopComb.exists_isUnit_degree_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isUnit_degree_conj

#check @TopComb.fixedIncl_mem_fixedPoints
/--
info: 'TopComb.fixedIncl_mem_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedIncl_mem_fixedPoints

#check @TopComb.weylRestrict
/--
info: 'TopComb.weylRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylRestrict

#check @TopComb.LieCongruenceAssumptions.exists_degree_weylRestrict_eq
/--
info: 'TopComb.LieCongruenceAssumptions.exists_degree_weylRestrict_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.exists_degree_weylRestrict_eq

#check @TopComb.LieCongruenceAssumptions.exists_congruence
/--
info: 'TopComb.LieCongruenceAssumptions.exists_congruence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.exists_congruence

#check @TopComb.LieCongruenceAssumptions.exists_congruences_and_triangularSystem
/--
info: 'TopComb.LieCongruenceAssumptions.exists_congruences_and_triangularSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.exists_congruences_and_triangularSystem

#check @TopComb.LieCongruenceAssumptions.exists_congruences
/--
info: 'TopComb.LieCongruenceAssumptions.exists_congruences' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.exists_congruences

#check @TopComb.LieCongruenceAssumptions.exists_triangularSystem
/--
info: 'TopComb.LieCongruenceAssumptions.exists_triangularSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.exists_triangularSystem

#check @TopComb.LieCongruenceAssumptions.exists_basis
/--
info: 'TopComb.LieCongruenceAssumptions.exists_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.exists_basis

#check @TopComb.LieCongruenceAssumptions.exponent_quotient
/--
info: 'TopComb.LieCongruenceAssumptions.exponent_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.exponent_quotient

#check @TopComb.LieCongruenceAssumptions.degreeSubgroup_eq_of_finite
/--
info: 'TopComb.LieCongruenceAssumptions.degreeSubgroup_eq_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.degreeSubgroup_eq_of_finite

#check @TopComb.HopfOrientationOn
/--
info: 'TopComb.HopfOrientationOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientationOn

#check @TopComb.HopfOrientationOn.restrict
/--
info: 'TopComb.HopfOrientationOn.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientationOn.restrict

#check @TopComb.HopfOrientationOn.degree
/--
info: 'TopComb.HopfOrientationOn.degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientationOn.degree

#check @TopComb.HopfOrientationOn.degree_restrict
/--
info: 'TopComb.HopfOrientationOn.degree_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientationOn.degree_restrict

#check @TopComb.HopfOrientationOn.degree_spec
/--
info: 'TopComb.HopfOrientationOn.degree_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientationOn.degree_spec

#check @TopComb.HopfOrientationOn.degree_eq_of_isGHomotopic
/--
info: 'TopComb.HopfOrientationOn.degree_eq_of_isGHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientationOn.degree_eq_of_isGHomotopic

#check @TopComb.HopfOrientationOn.degree_eq_of_conj
/--
info: 'TopComb.HopfOrientationOn.degree_eq_of_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientationOn.degree_eq_of_conj

#check @TopComb.HopfOrientationOn.degree_eq_zero_of_conj
/--
info: 'TopComb.HopfOrientationOn.degree_eq_zero_of_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientationOn.degree_eq_zero_of_conj

#check @TopComb.HopfOrientationOn.IsInvariant
/--
info: 'TopComb.HopfOrientationOn.IsInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientationOn.IsInvariant

#check @TopComb.HopfOrientationOn.exists_isInvariant
/--
info: 'TopComb.HopfOrientationOn.exists_isInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientationOn.exists_isInvariant

#check @TopComb.subgroupClasses
/--
info: 'TopComb.subgroupClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupClasses

#check @TopComb.mk_mem_subgroupClasses
/--
info: 'TopComb.mk_mem_subgroupClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_subgroupClasses

#check @TopComb.HopfOrientationOn.degreeFunction
/--
info: 'TopComb.HopfOrientationOn.degreeFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientationOn.degreeFunction

#check @TopComb.HopfOrientationOn.degreeFunction_mk
/--
info: 'TopComb.HopfOrientationOn.degreeFunction_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientationOn.degreeFunction_mk

#check @TopComb.HopfOrientationOn.degreeFunction_eq_of_isGHomotopic
/--
info: 'TopComb.HopfOrientationOn.degreeFunction_eq_of_isGHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientationOn.degreeFunction_eq_of_isGHomotopic

#check @TopComb.isClosed_mapConjSubgroup
/--
info: 'TopComb.isClosed_mapConjSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_mapConjSubgroup

#check @TopComb.mapConjSubgroup_eq_of_le
/--
info: 'TopComb.mapConjSubgroup_eq_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapConjSubgroup_eq_of_le

#check @TopComb.mapConjSubgroup_eq_of_le_of_le
/--
info: 'TopComb.mapConjSubgroup_eq_of_le_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapConjSubgroup_eq_of_le_of_le

#check @TopComb.notMem_aboveFamily_of_isClosed
/--
info: 'TopComb.notMem_aboveFamily_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.notMem_aboveFamily_of_isClosed

#check @TopComb.isotropyIn_aboveFamily_inter
/--
info: 'TopComb.isotropyIn_aboveFamily_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotropyIn_aboveFamily_inter

#check @TopComb.isotropyIn_induction
/--
info: 'TopComb.isotropyIn_induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotropyIn_induction

#check @TopComb.weylSupport_eq_hopfSupport
/--
info: 'TopComb.weylSupport_eq_hopfSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylSupport_eq_hopfSupport

#check @TopComb.HopfOrientation.orientationOn
/--
info: 'TopComb.HopfOrientation.orientationOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientation.orientationOn

#check @TopComb.HopfOrientation.degree_orientationOn
/--
info: 'TopComb.HopfOrientation.degree_orientationOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientation.degree_orientationOn

#check @TopComb.HopfAssumptions.cellular
/--
info: 'TopComb.HopfAssumptions.cellular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.cellular

#check @TopComb.HopfAssumptions.exists_degree_eq_of_cellular
/--
info: 'TopComb.HopfAssumptions.exists_degree_eq_of_cellular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.exists_degree_eq_of_cellular

#check @TopComb.HopfAssumptions.degree_modEq_of_cellular
/--
info: 'TopComb.HopfAssumptions.degree_modEq_of_cellular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.degree_modEq_of_cellular

#check @TopComb.HopfAssumptions.isGHomotopic_iff_of_cellular
/--
info: 'TopComb.HopfAssumptions.isGHomotopic_iff_of_cellular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.isGHomotopic_iff_of_cellular

#check @TopComb.LieHopfAssumptions.hopfAssumptions
/--
info: 'TopComb.LieHopfAssumptions.hopfAssumptions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieHopfAssumptions.hopfAssumptions

#check @TopComb.isClosedMap_smul_fixedPoints
/--
info: 'TopComb.isClosedMap_smul_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedMap_smul_fixedPoints

#check @TopComb.exists_glue_fixedPoints_of_compact
/--
info: 'TopComb.exists_glue_fixedPoints_of_compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_glue_fixedPoints_of_compact

#check @TopComb.IsGHomotopyOn.exists_addClass_of_compact
/--
info: 'TopComb.IsGHomotopyOn.exists_addClass_of_compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGHomotopyOn.exists_addClass_of_compact

#check @TopComb.ClosedHopfOrbit
/--
info: 'TopComb.ClosedHopfOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedHopfOrbit

#check @TopComb.ClosedHopfOrbit.degree
/--
info: 'TopComb.ClosedHopfOrbit.degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedHopfOrbit.degree

#check @TopComb.ClosedHopfOrbit.cyclicPair
/--
info: 'TopComb.ClosedHopfOrbit.cyclicPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedHopfOrbit.cyclicPair

#check @TopComb.ClosedHopfOrbit.degree_modEq
/--
info: 'TopComb.ClosedHopfOrbit.degree_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedHopfOrbit.degree_modEq

#check @TopComb.ClosedHopfOrbit.exists_weylMap
/--
info: 'TopComb.ClosedHopfOrbit.exists_weylMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedHopfOrbit.exists_weylMap

#check @TopComb.ClosedHopfOrbit.exists_homotopy
/--
info: 'TopComb.ClosedHopfOrbit.exists_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedHopfOrbit.exists_homotopy

#check @TopComb.exists_homotopy_addClass_of_isClosed
/--
info: 'TopComb.exists_homotopy_addClass_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_addClass_of_isClosed

#check @TopComb.exists_conjRepresentatives
/--
info: 'TopComb.exists_conjRepresentatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_conjRepresentatives

#check @TopComb.exists_conjRepresentatives_mem
/--
info: 'TopComb.exists_conjRepresentatives_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_conjRepresentatives_mem

#check @TopComb.ConjRepresentatives.finite
/--
info: 'TopComb.ConjRepresentatives.finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConjRepresentatives.finite

#check @TopComb.ConjRepresentatives.equivClasses
/--
info: 'TopComb.ConjRepresentatives.equivClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConjRepresentatives.equivClasses

#check @TopComb.ConjRepresentatives.eq_or_card_lt
/--
info: 'TopComb.ConjRepresentatives.eq_or_card_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConjRepresentatives.eq_or_card_lt

#check @TopComb.isClosed_of_mem_degreeSupport
/--
info: 'TopComb.isClosed_of_mem_degreeSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_of_mem_degreeSupport

#check @TopComb.CellSuspensionHopf
/--
info: 'TopComb.CellSuspensionHopf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf

#check @TopComb.LieHopfAssumptions.suspensionHopf
/--
info: 'TopComb.LieHopfAssumptions.suspensionHopf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieHopfAssumptions.suspensionHopf

#check @TopComb.CellSuspensionHopf.degreeVector
/--
info: 'TopComb.CellSuspensionHopf.degreeVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.degreeVector

#check @TopComb.CellSuspensionHopf.finite_representatives
/--
info: 'TopComb.CellSuspensionHopf.finite_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.finite_representatives

#check @TopComb.CellSuspensionHopf.degreeVector_add
/--
info: 'TopComb.CellSuspensionHopf.degreeVector_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.degreeVector_add

#check @TopComb.CellSuspensionHopf.degreeVector_neg
/--
info: 'TopComb.CellSuspensionHopf.degreeVector_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.degreeVector_neg

#check @TopComb.CellSuspensionHopf.degreeVector_zero
/--
info: 'TopComb.CellSuspensionHopf.degreeVector_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.degreeVector_zero

#check @TopComb.CellSuspensionHopf.isGHomotopic_iff
/--
info: 'TopComb.CellSuspensionHopf.isGHomotopic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.isGHomotopic_iff

#check @TopComb.CellSuspensionHopf.isPointedGHomotopic_iff
/--
info: 'TopComb.CellSuspensionHopf.isPointedGHomotopic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.isPointedGHomotopic_iff

#check @TopComb.CellSuspensionHopf.classDegree
/--
info: 'TopComb.CellSuspensionHopf.classDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.classDegree

#check @TopComb.CellSuspensionHopf.classDegree_mk
/--
info: 'TopComb.CellSuspensionHopf.classDegree_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.classDegree_mk

#check @TopComb.CellSuspensionHopf.classDegree_injective
/--
info: 'TopComb.CellSuspensionHopf.classDegree_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.classDegree_injective

#check @TopComb.CellSuspensionHopf.classDegree_add
/--
info: 'TopComb.CellSuspensionHopf.classDegree_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.classDegree_add

#check @TopComb.CellSuspensionHopf.addCommGroup
/--
info: 'TopComb.CellSuspensionHopf.addCommGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.addCommGroup

#check @TopComb.CellSuspensionHopf.degreeHom
/--
info: 'TopComb.CellSuspensionHopf.degreeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.degreeHom

#check @TopComb.CellSuspensionHopf.degreeHom_injective
/--
info: 'TopComb.CellSuspensionHopf.degreeHom_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.degreeHom_injective

#check @TopComb.CellSuspensionHopf.degreeSubgroup
/--
info: 'TopComb.CellSuspensionHopf.degreeSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.degreeSubgroup

#check @TopComb.CellSuspensionHopf.degreeVector_mem
/--
info: 'TopComb.CellSuspensionHopf.degreeVector_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.degreeVector_mem

#check @TopComb.CellSuspensionHopf.dvd_degreeVector
/--
info: 'TopComb.CellSuspensionHopf.dvd_degreeVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.dvd_degreeVector

#check @TopComb.CellSuspensionHopf.exists_degreeVector_eq
/--
info: 'TopComb.CellSuspensionHopf.exists_degreeVector_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.exists_degreeVector_eq

#check @TopComb.CellSuspensionHopf.index_degreeSubgroup
/--
info: 'TopComb.CellSuspensionHopf.index_degreeSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.index_degreeSubgroup

#check @TopComb.CellSuspensionHopf.range_degreeHom
/--
info: 'TopComb.CellSuspensionHopf.range_degreeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSuspensionHopf.range_degreeHom

#check @TopComb.RelGCWComplex.exists_cube_of_mem_openCell
/--
info: 'TopComb.RelGCWComplex.exists_cube_of_mem_openCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_cube_of_mem_openCell

#check @TopComb.RelGCWComplex.fixedAbove_subset_skeletonLT
/--
info: 'TopComb.RelGCWComplex.fixedAbove_subset_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.fixedAbove_subset_skeletonLT

#check @TopComb.RelGCWComplex.fixedPoints_subset_of_hasCoveringDimLE
/--
info: 'TopComb.RelGCWComplex.fixedPoints_subset_of_hasCoveringDimLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.fixedPoints_subset_of_hasCoveringDimLE

#check @TopComb.RelGCWComplex.add_le_of_hasCoveringDimLE
/--
info: 'TopComb.RelGCWComplex.add_le_of_hasCoveringDimLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.add_le_of_hasCoveringDimLE

#check @TopComb.exists_isLocallyEuclideanAt_normalizerQuotient
/--
info: 'TopComb.exists_isLocallyEuclideanAt_normalizerQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLocallyEuclideanAt_normalizerQuotient

#check @TopComb.RelGCWComplex.fixedPoints_subset_of_infinite
/--
info: 'TopComb.RelGCWComplex.fixedPoints_subset_of_infinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.fixedPoints_subset_of_infinite

#check @TopComb.LieHopfAssumptions
/--
info: 'TopComb.LieHopfAssumptions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieHopfAssumptions

#check @TopComb.LieHopfAssumptions.cellular
/--
info: 'TopComb.LieHopfAssumptions.cellular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieHopfAssumptions.cellular

#check @TopComb.congruenceSubgroup
/--
info: 'TopComb.congruenceSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.congruenceSubgroup

#check @TopComb.mem_congruenceSubgroup
/--
info: 'TopComb.mem_congruenceSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_congruenceSubgroup

#check @TopComb.exists_triangularSystem_of_congruences
/--
info: 'TopComb.exists_triangularSystem_of_congruences' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_triangularSystem_of_congruences

#check @TopComb.IsWeylModel
/--
info: 'TopComb.IsWeylModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWeylModel

#check @TopComb.isWeylModel_subtype
/--
info: 'TopComb.isWeylModel_subtype' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isWeylModel_subtype

#check @TopComb.IsWeylModel.mem_fixedPoints_iff
/--
info: 'TopComb.IsWeylModel.mem_fixedPoints_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWeylModel.mem_fixedPoints_iff

#check @TopComb.IsWeylModel.fixedPoints_weylPreimage_subset
/--
info: 'TopComb.IsWeylModel.fixedPoints_weylPreimage_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWeylModel.fixedPoints_weylPreimage_subset

#check @TopComb.IsWeylModel.image_fixedPoints
/--
info: 'TopComb.IsWeylModel.image_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWeylModel.image_fixedPoints

#check @TopComb.IsWeylModel.fixedHomeomorph
/--
info: 'TopComb.IsWeylModel.fixedHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWeylModel.fixedHomeomorph

#check @TopComb.IsWeylModel.coe_fixedHomeomorph
/--
info: 'TopComb.IsWeylModel.coe_fixedHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWeylModel.coe_fixedHomeomorph

#check @TopComb.IsWeylModel.weylPreimage_stabilizer
/--
info: 'TopComb.IsWeylModel.weylPreimage_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWeylModel.weylPreimage_stabilizer

#check @TopComb.exists_weylPreimage_translation
/--
info: 'TopComb.exists_weylPreimage_translation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_weylPreimage_translation

#check @TopComb.weylPreimage_injective
/--
info: 'TopComb.weylPreimage_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylPreimage_injective

#check @TopComb.weylPreimage_trivial
/--
info: 'TopComb.weylPreimage_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylPreimage_trivial

#check @TopComb.weylPreimage_univ
/--
info: 'TopComb.weylPreimage_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylPreimage_univ

#check @TopComb.GSuspension.smul_fixedBase
/--
info: 'TopComb.GSuspension.smul_fixedBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.smul_fixedBase

#check @TopComb.GSuspension.fixedIncl
/--
info: 'TopComb.GSuspension.fixedIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.fixedIncl

#check @TopComb.GSuspension.fixedIncl_q
/--
info: 'TopComb.GSuspension.fixedIncl_q' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.fixedIncl_q

#check @TopComb.GSuspension.fixedIncl_pt
/--
info: 'TopComb.GSuspension.fixedIncl_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.fixedIncl_pt

#check @TopComb.GSuspension.isClosedEmbedding_fixedIncl
/--
info: 'TopComb.GSuspension.isClosedEmbedding_fixedIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.isClosedEmbedding_fixedIncl

#check @TopComb.GSuspension.isWeylModel_fixedIncl
/--
info: 'TopComb.GSuspension.isWeylModel_fixedIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.isWeylModel_fixedIncl

#check @TopComb.exists_weylHomotopy_of_isClosed
/--
info: 'TopComb.exists_weylHomotopy_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_weylHomotopy_of_isClosed

#check @TopComb.exists_weylHomotopy_of_infinite
/--
info: 'TopComb.exists_weylHomotopy_of_infinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_weylHomotopy_of_infinite

#check @TopComb.continuousSMul_weylFixedPoints
/--
info: 'TopComb.continuousSMul_weylFixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_weylFixedPoints

#check @TopComb.discreteTopology_normalizerQuotient
/--
info: 'TopComb.discreteTopology_normalizerQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.discreteTopology_normalizerQuotient

#check @TopComb.RelGCWComplex.closedWeylPair
/--
info: 'TopComb.RelGCWComplex.closedWeylPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.closedWeylPair

#check @TopComb.RelGCWComplex.mem_closedWeylPair_skeletonLT
/--
info: 'TopComb.RelGCWComplex.mem_closedWeylPair_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.mem_closedWeylPair_skeletonLT

#check @TopComb.RelGCWComplex.IsSubcomplex.closedWeylRel
/--
info: 'TopComb.RelGCWComplex.IsSubcomplex.closedWeylRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.IsSubcomplex.closedWeylRel

#check @TopComb.RelGCWComplex.IsSubcomplex.mem_closedWeylRel_skeletonLT
/--
info: 'TopComb.RelGCWComplex.IsSubcomplex.mem_closedWeylRel_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.IsSubcomplex.mem_closedWeylRel_skeletonLT

#check @TopComb.RelGCWComplex.IsSubcomplex.univ_subset_closedWeylRel
/--
info: 'TopComb.RelGCWComplex.IsSubcomplex.univ_subset_closedWeylRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.IsSubcomplex.univ_subset_closedWeylRel

#check @TopComb.RelGCWComplex.IsSubcomplex.isZero_integralCohomology_of_isClosed
/--
info: 'TopComb.RelGCWComplex.IsSubcomplex.isZero_integralCohomology_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.IsSubcomplex.isZero_integralCohomology_of_isClosed

#check @TopComb.isClosed_weylPreimage
/--
info: 'TopComb.isClosed_weylPreimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_weylPreimage

#check @TopComb.finite_normalizerQuotient_weylPreimage
/--
info: 'TopComb.finite_normalizerQuotient_weylPreimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_normalizerQuotient_weylPreimage

#check @TopComb.LieCongruenceAssumptions.fixedComplex
/--
info: 'TopComb.LieCongruenceAssumptions.fixedComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.fixedComplex

#check @TopComb.LieCongruenceAssumptions.isWeylModel_suspension
/--
info: 'TopComb.LieCongruenceAssumptions.isWeylModel_suspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.isWeylModel_suspension

#check @TopComb.LieCongruenceAssumptions.weyl
/--
info: 'TopComb.LieCongruenceAssumptions.weyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruenceAssumptions.weyl
