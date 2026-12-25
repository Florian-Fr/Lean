import TopComb.EquivariantHomotopy.HomotopyRepDegree.PGroupDimensions
import TopComb.EquivariantHopf.RealSpheres.UnitSphereDegree
import TopComb.EquivariantHopf.RealSpheres.PGroupMaps
import TopComb.GroupTheory.ConjugatePairs
import TopComb.GroupTheory.IsometryComponents
import TopComb.EquivariantHopf.RealSpheres.ConjugateComponents

/-! Maps of degree prime to `p` between representation spheres and conjugate irreducible
components: public declarations and their transitive axioms. -/

-- TopComb.EquivariantHomotopy.HomotopyRepDegree.PGroupDimensions

#check TopComb.HomotopyRep.degree_eq_zero_of_ne
/-- info: 'TopComb.HomotopyRep.degree_eq_zero_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.degree_eq_zero_of_ne

#check TopComb.HomotopyRep.eq_of_not_dvd_coneDegree
/-- info: 'TopComb.HomotopyRep.eq_of_not_dvd_coneDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.eq_of_not_dvd_coneDegree

#check TopComb.HomotopyRep.dim_eq_and_not_dvd_of_prime_index
/-- info: 'TopComb.HomotopyRep.dim_eq_and_not_dvd_of_prime_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.dim_eq_and_not_dvd_of_prime_index

#check TopComb.HomotopyRep.dim_eq_and_not_dvd_of_isPGroup
/-- info: 'TopComb.HomotopyRep.dim_eq_and_not_dvd_of_isPGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.dim_eq_and_not_dvd_of_isPGroup

-- TopComb.EquivariantHopf.RealSpheres.UnitSphereDegree

#check TopComb.realIsometryOfFinrankEq
/-- info: 'TopComb.realIsometryOfFinrankEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realIsometryOfFinrankEq

#check TopComb.isometryDegree
/-- info: 'TopComb.isometryDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isometryDegree

#check TopComb.unitSphereDegree
/-- info: 'TopComb.unitSphereDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitSphereDegree

#check TopComb.isUnit_degree_ofIsometry
/-- info: 'TopComb.isUnit_degree_ofIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUnit_degree_ofIsometry

#check TopComb.natAbs_isometryDegree_eq
/-- info: 'TopComb.natAbs_isometryDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natAbs_isometryDegree_eq

#check TopComb.natAbs_unitSphereDegree
/-- info: 'TopComb.natAbs_unitSphereDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natAbs_unitSphereDegree

#check TopComb.unitSphereDegree_of_finrank_eq_zero
/-- info: 'TopComb.unitSphereDegree_of_finrank_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitSphereDegree_of_finrank_eq_zero

#check TopComb.isUnit_sphereDegree
/-- info: 'TopComb.isUnit_sphereDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUnit_sphereDegree

#check TopComb.natAbs_degree_sphereMap
/-- info: 'TopComb.natAbs_degree_sphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natAbs_degree_sphereMap

#check TopComb.natAbs_coneDegree_eq
/-- info: 'TopComb.natAbs_coneDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natAbs_coneDegree_eq

#check TopComb.natAbs_degree_eq
/-- info: 'TopComb.natAbs_degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natAbs_degree_eq

#check TopComb.natAbs_complexSphereDegree
/-- info: 'TopComb.natAbs_complexSphereDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natAbs_complexSphereDegree

-- TopComb.EquivariantHopf.RealSpheres.PGroupMaps

#check TopComb.RepSphere.degree
/-- info: 'TopComb.RepSphere.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.degree

#check TopComb.RepSphere.natAbs_coneDegree_fixedPointsMap_bot
/-- info: 'TopComb.RepSphere.natAbs_coneDegree_fixedPointsMap_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.natAbs_coneDegree_fixedPointsMap_bot

#check TopComb.RepSphere.dim_bot
/-- info: 'TopComb.RepSphere.dim_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.dim_bot

#check TopComb.RepSphere.finrank_eq_of_degree_ne_zero
/-- info: 'TopComb.RepSphere.finrank_eq_of_degree_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.finrank_eq_of_degree_ne_zero

#check TopComb.RepSphere.exists_isCoprime_degree
/-- info: 'TopComb.RepSphere.exists_isCoprime_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.exists_isCoprime_degree

#check TopComb.RepSphere.dim_eq_of_not_dvd_degree
/-- info: 'TopComb.RepSphere.dim_eq_of_not_dvd_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.dim_eq_of_not_dvd_degree

#check TopComb.RepSphere.exists_not_dvd_degree_iff
/-- info: 'TopComb.RepSphere.exists_not_dvd_degree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.exists_not_dvd_degree_iff

#check TopComb.RepSphere.isotropyTypes_subset
/-- info: 'TopComb.RepSphere.isotropyTypes_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.isotropyTypes_subset

#check TopComb.RepSphere.isotropyTypes_eq
/-- info: 'TopComb.RepSphere.isotropyTypes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.isotropyTypes_eq

#check TopComb.UnitaryRep.realMap
/-- info: 'TopComb.UnitaryRep.realMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.realMap

#check TopComb.UnitaryRep.natAbs_degree_realMap
/-- info: 'TopComb.UnitaryRep.natAbs_degree_realMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.natAbs_degree_realMap

#check TopComb.UnitaryRep.dim_realRep_eq_iff
/-- info: 'TopComb.UnitaryRep.dim_realRep_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.dim_realRep_eq_iff

#check TopComb.UnitaryRep.finrank_eq_of_degree_ne_zero
/-- info: 'TopComb.UnitaryRep.finrank_eq_of_degree_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.finrank_eq_of_degree_ne_zero

#check TopComb.UnitaryRep.exists_not_dvd_degree_iff
/-- info: 'TopComb.UnitaryRep.exists_not_dvd_degree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_not_dvd_degree_iff

#check TopComb.UnitaryRep.isotropyTypes_eq
/-- info: 'TopComb.UnitaryRep.isotropyTypes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.isotropyTypes_eq

-- TopComb.GroupTheory.ConjugatePairs

#check TopComb.IsGaloisConjugate
/-- info: 'TopComb.IsGaloisConjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGaloisConjugate

#check TopComb.IsGaloisConjugate.symm
/-- info: 'TopComb.IsGaloisConjugate.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGaloisConjugate.symm

#check TopComb.isGaloisConjugate_character_iff
/-- info: 'TopComb.isGaloisConjugate_character_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGaloisConjugate_character_iff

#check TopComb.IrreducibleDecomposition
/-- info: 'TopComb.IrreducibleDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrreducibleDecomposition

#check TopComb.IrreducibleDecomposition.character_eq
/-- info: 'TopComb.IrreducibleDecomposition.character_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrreducibleDecomposition.character_eq

#check TopComb.exists_equiv_of_card_fiber_eq
/-- info: 'TopComb.exists_equiv_of_card_fiber_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equiv_of_card_fiber_eq

#check TopComb.simpleClass
/-- info: 'TopComb.simpleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simpleClass

#check TopComb.exists_representative
/-- info: 'TopComb.exists_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_representative

#check TopComb.IrreducibleDecomposition.of_eq_sum
/-- info: 'TopComb.IrreducibleDecomposition.of_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrreducibleDecomposition.of_eq_sum

#check TopComb.dim_of_eq_iff
/-- info: 'TopComb.dim_of_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dim_of_eq_iff

#check TopComb.isGaloisConjugate_iff_finrank_invariants
/-- info: 'TopComb.isGaloisConjugate_iff_finrank_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGaloisConjugate_iff_finrank_invariants

#check TopComb.IrreducibleDecomposition.finrank_invariants_eq_iff
/-- info: 'TopComb.IrreducibleDecomposition.finrank_invariants_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrreducibleDecomposition.finrank_invariants_eq_iff

#check TopComb.isGaloisConjugate_of_invariants_eq_bot
/-- info: 'TopComb.isGaloisConjugate_of_invariants_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGaloisConjugate_of_invariants_eq_bot

-- TopComb.GroupTheory.IsometryComponents

#check TopComb.IsometryRep.toRep
/-- info: 'TopComb.IsometryRep.toRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.toRep

#check TopComb.IsometryRep.toRep_apply
/-- info: 'TopComb.IsometryRep.toRep_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.toRep_apply

#check TopComb.IsometryRep.fixed
/-- info: 'TopComb.IsometryRep.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.fixed

#check TopComb.IsometryRep.mem_fixed
/-- info: 'TopComb.IsometryRep.mem_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.mem_fixed

#check TopComb.IsometryRep.fixed_eq_invariants
/-- info: 'TopComb.IsometryRep.fixed_eq_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.fixed_eq_invariants

#check TopComb.IsometryRep.finrank_fixed
/-- info: 'TopComb.IsometryRep.finrank_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.finrank_fixed

#check TopComb.IsometryRep.fixed_bot
/-- info: 'TopComb.IsometryRep.fixed_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.fixed_bot

#check TopComb.IsometryRep.fixedSubrep
/-- info: 'TopComb.IsometryRep.fixedSubrep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.fixedSubrep

#check TopComb.IsometryRep.restrict
/-- info: 'TopComb.IsometryRep.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.restrict

#check TopComb.IsometryRep.coe_restrict_apply
/-- info: 'TopComb.IsometryRep.coe_restrict_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.coe_restrict_apply

#check TopComb.IsometryRep.toRep_restrict
/-- info: 'TopComb.IsometryRep.toRep_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.toRep_restrict

#check TopComb.IsometryRep.mem_fixed_restrict
/-- info: 'TopComb.IsometryRep.mem_fixed_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.mem_fixed_restrict

#check TopComb.IsometryRep.fixed_eq_bot_or_top
/-- info: 'TopComb.IsometryRep.fixed_eq_bot_or_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.fixed_eq_bot_or_top

#check TopComb.IsometryRep.exists_orthogonal_decomposition
/-- info: 'TopComb.IsometryRep.exists_orthogonal_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.exists_orthogonal_decomposition

#check TopComb.IsometryRep.isCyclic_of_isIrreducible
/-- info: 'TopComb.IsometryRep.isCyclic_of_isIrreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.isCyclic_of_isIrreducible

#check TopComb.IsometryRep.isCyclic_of_free
/-- info: 'TopComb.IsometryRep.isCyclic_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.isCyclic_of_free

#check TopComb.IsometryRep.ConjugateInPairs
/-- info: 'TopComb.IsometryRep.ConjugateInPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.ConjugateInPairs

#check TopComb.IsometryRep.isGaloisConjugate_iff_finrank_fixed
/-- info: 'TopComb.IsometryRep.isGaloisConjugate_iff_finrank_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.isGaloisConjugate_iff_finrank_fixed

#check TopComb.IsometryRep.finrank_fixed_eq_iff
/-- info: 'TopComb.IsometryRep.finrank_fixed_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.finrank_fixed_eq_iff

#check TopComb.IsometryRep.exists_orthogonal_pairs
/-- info: 'TopComb.IsometryRep.exists_orthogonal_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.exists_orthogonal_pairs

#check TopComb.IsometryRep.conjugateInPairs_iff
/-- info: 'TopComb.IsometryRep.conjugateInPairs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.conjugateInPairs_iff

#check TopComb.IsometryRep.exists_decomposition_fixed_eq_bot
/-- info: 'TopComb.IsometryRep.exists_decomposition_fixed_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.exists_decomposition_fixed_eq_bot

#check TopComb.IsometryRep.isGaloisConjugate_of_fixed_eq_bot
/-- info: 'TopComb.IsometryRep.isGaloisConjugate_of_fixed_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.isGaloisConjugate_of_fixed_eq_bot

#check TopComb.IsometryRep.isGaloisConjugate_of_faithful
/-- info: 'TopComb.IsometryRep.isGaloisConjugate_of_faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsometryRep.isGaloisConjugate_of_faithful

-- TopComb.EquivariantHopf.RealSpheres.ConjugateComponents

#check TopComb.RepSphere.fixedPoints_eq_empty_iff
/-- info: 'TopComb.RepSphere.fixedPoints_eq_empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.fixedPoints_eq_empty_iff

#check TopComb.RepSphere.fixedPoints_eq_univ
/-- info: 'TopComb.RepSphere.fixedPoints_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.fixedPoints_eq_univ

#check TopComb.RepSphere.eq_one_of_smul_eq
/-- info: 'TopComb.RepSphere.eq_one_of_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.eq_one_of_smul_eq

#check TopComb.RepSphere.isCyclic_of_fixedPoints_eq_empty
/-- info: 'TopComb.RepSphere.isCyclic_of_fixedPoints_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.isCyclic_of_fixedPoints_eq_empty

#check TopComb.RepSphere.conjugateInPairs_iff
/-- info: 'TopComb.RepSphere.conjugateInPairs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.conjugateInPairs_iff

#check TopComb.RepSphere.exists_not_dvd_degree_iff_conjugateInPairs
/-- info: 'TopComb.RepSphere.exists_not_dvd_degree_iff_conjugateInPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.exists_not_dvd_degree_iff_conjugateInPairs

#check TopComb.RepSphere.exists_not_dvd_degree_iff_exists_equiv
/-- info: 'TopComb.RepSphere.exists_not_dvd_degree_iff_exists_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.exists_not_dvd_degree_iff_exists_equiv

#check TopComb.RepSphere.exists_decomposition_maps
/-- info: 'TopComb.RepSphere.exists_decomposition_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RepSphere.exists_decomposition_maps

#check TopComb.UnitaryRep.fixedPoints_eq_empty_iff
/-- info: 'TopComb.UnitaryRep.fixedPoints_eq_empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedPoints_eq_empty_iff

#check TopComb.UnitaryRep.fixedPoints_eq_univ
/-- info: 'TopComb.UnitaryRep.fixedPoints_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedPoints_eq_univ

#check TopComb.UnitaryRep.eq_one_of_smul_eq
/-- info: 'TopComb.UnitaryRep.eq_one_of_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.eq_one_of_smul_eq

#check TopComb.UnitaryRep.isCyclic_of_fixedPoints_eq_empty
/-- info: 'TopComb.UnitaryRep.isCyclic_of_fixedPoints_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.isCyclic_of_fixedPoints_eq_empty

#check TopComb.UnitaryRep.conjugateInPairs_iff
/-- info: 'TopComb.UnitaryRep.conjugateInPairs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.conjugateInPairs_iff

#check TopComb.UnitaryRep.exists_not_dvd_degree_iff_conjugateInPairs
/-- info: 'TopComb.UnitaryRep.exists_not_dvd_degree_iff_conjugateInPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_not_dvd_degree_iff_conjugateInPairs

#check TopComb.UnitaryRep.exists_not_dvd_degree_iff_exists_equiv
/-- info: 'TopComb.UnitaryRep.exists_not_dvd_degree_iff_exists_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_not_dvd_degree_iff_exists_equiv

#check TopComb.UnitaryRep.exists_decomposition_maps
/-- info: 'TopComb.UnitaryRep.exists_decomposition_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_decomposition_maps
