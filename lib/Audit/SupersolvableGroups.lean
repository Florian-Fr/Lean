import TopComb.SupersolvableGroups.Overview

/-! Supersolvable groups and the theorem of Iwasawa. -/

#check @TopComb.IsCyclicNormalSeries
/--
info: 'TopComb.IsCyclicNormalSeries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCyclicNormalSeries

#check @TopComb.IsSupersolvable
/--
info: 'TopComb.IsSupersolvable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSupersolvable

#check @TopComb.isCyclic_quotient_iff
/--
info: 'TopComb.isCyclic_quotient_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCyclic_quotient_iff

#check @TopComb.isSupersolvable_iff
/--
info: 'TopComb.isSupersolvable_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSupersolvable_iff

#check @TopComb.IsSupersolvable.of_surjective
/--
info: 'TopComb.IsSupersolvable.of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSupersolvable.of_surjective

#check @TopComb.IsSupersolvable.of_injective
/--
info: 'TopComb.IsSupersolvable.of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSupersolvable.of_injective

#check @TopComb.isSupersolvable_congr
/--
info: 'TopComb.isSupersolvable_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSupersolvable_congr

#check @TopComb.IsSupersolvable.subgroup
/--
info: 'TopComb.IsSupersolvable.subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSupersolvable.subgroup

#check @TopComb.IsSupersolvable.quotient
/--
info: 'TopComb.IsSupersolvable.quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSupersolvable.quotient

#check @TopComb.isSupersolvable_of_subsingleton
/--
info: 'TopComb.isSupersolvable_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSupersolvable_of_subsingleton

#check @TopComb.isSupersolvable_of_normal
/--
info: 'TopComb.isSupersolvable_of_normal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSupersolvable_of_normal

#check @TopComb.isSupersolvable_of_isCyclic
/--
info: 'TopComb.isSupersolvable_of_isCyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSupersolvable_of_isCyclic

#check @TopComb.IsSupersolvable.isSolvable
/--
info: 'TopComb.IsSupersolvable.isSolvable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSupersolvable.isSolvable

#check @TopComb.covBy_of_prime_relIndex
/--
info: 'TopComb.covBy_of_prime_relIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.covBy_of_prime_relIndex

#check @TopComb.normal_zpowers_pow
/--
info: 'TopComb.normal_zpowers_pow' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normal_zpowers_pow

#check @TopComb.IsSupersolvable.exists_normal_card_prime
/--
info: 'TopComb.IsSupersolvable.exists_normal_card_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSupersolvable.exists_normal_card_prime

#check @TopComb.IsSupersolvable.exists_normal_relIndex_prime
/--
info: 'TopComb.IsSupersolvable.exists_normal_relIndex_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSupersolvable.exists_normal_relIndex_prime

#check @TopComb.IsSupersolvable.exists_primeSeries
/--
info: 'TopComb.IsSupersolvable.exists_primeSeries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSupersolvable.exists_primeSeries

#check @TopComb.IsSupersolvable.prime_index_of_isCoatom
/--
info: 'TopComb.IsSupersolvable.prime_index_of_isCoatom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSupersolvable.prime_index_of_isCoatom

#check @TopComb.IsSupersolvable.prime_relIndex
/--
info: 'TopComb.IsSupersolvable.prime_relIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSupersolvable.prime_relIndex

#check @TopComb.isSupersolvable_perm_fin_three
/--
info: 'TopComb.isSupersolvable_perm_fin_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSupersolvable_perm_fin_three

#check @TopComb.not_isSupersolvable_alternatingGroup_fin_four
/--
info: 'TopComb.not_isSupersolvable_alternatingGroup_fin_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isSupersolvable_alternatingGroup_fin_four

#check @TopComb.rank_eq_of_prime_relIndex
/--
info: 'TopComb.rank_eq_of_prime_relIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rank_eq_of_prime_relIndex

#check @TopComb.rank_eq_cardFactors
/--
info: 'TopComb.rank_eq_cardFactors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rank_eq_cardFactors

#check @TopComb.IsSupersolvable.cardFactors_covBy
/--
info: 'TopComb.IsSupersolvable.cardFactors_covBy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSupersolvable.cardFactors_covBy

#check @TopComb.isSupersolvable_of_isSimpleGroup
/--
info: 'TopComb.isSupersolvable_of_isSimpleGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSupersolvable_of_isSimpleGroup

#check @TopComb.isSupersolvable_of_rank
/--
info: 'TopComb.isSupersolvable_of_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSupersolvable_of_rank

#check @TopComb.isSupersolvable_iff_exists_rank
/--
info: 'TopComb.isSupersolvable_iff_exists_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSupersolvable_iff_exists_rank

#check @TopComb.HasNormalPComplement
/--
info: 'TopComb.HasNormalPComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasNormalPComplement

#check @TopComb.mem_iff_not_dvd_orderOf
/--
info: 'TopComb.mem_iff_not_dvd_orderOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_iff_not_dvd_orderOf

#check @TopComb.HasNormalPComplement.of_injective
/--
info: 'TopComb.HasNormalPComplement.of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasNormalPComplement.of_injective

#check @TopComb.HasNormalPComplement.of_normal
/--
info: 'TopComb.HasNormalPComplement.of_normal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasNormalPComplement.of_normal

#check @TopComb.HasNormalPComplement.of_quotient
/--
info: 'TopComb.HasNormalPComplement.of_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasNormalPComplement.of_quotient

#check @TopComb.lt_normalizer_inf_of_lt
/--
info: 'TopComb.lt_normalizer_inf_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lt_normalizer_inf_of_lt

#check @TopComb.exists_mem_centralizer_mul
/--
info: 'TopComb.exists_mem_centralizer_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_centralizer_mul

#check @TopComb.mem_sylow_smul
/--
info: 'TopComb.mem_sylow_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_sylow_smul

#check @TopComb.exists_mem_centralizer_smul_eq
/--
info: 'TopComb.exists_mem_centralizer_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_centralizer_smul_eq

#check @TopComb.focalSubgroup_le_commutator_of_normalizers
/--
info: 'TopComb.focalSubgroup_le_commutator_of_normalizers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.focalSubgroup_le_commutator_of_normalizers

#check @TopComb.hasNormalPComplement_of_normalizers
/--
info: 'TopComb.hasNormalPComplement_of_normalizers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasNormalPComplement_of_normalizers

#check @TopComb.HasNormalPComplement.of_quotient_of_card_eq
/--
info: 'TopComb.HasNormalPComplement.of_quotient_of_card_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasNormalPComplement.of_quotient_of_card_eq

#check @TopComb.IsSupersolvable.hasNormalPComplement
/--
info: 'TopComb.IsSupersolvable.hasNormalPComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSupersolvable.hasNormalPComplement

#check @TopComb.covBy_map_subtype
/--
info: 'TopComb.covBy_map_subtype' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.covBy_map_subtype

#check @TopComb.covBy_comap
/--
info: 'TopComb.covBy_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.covBy_comap

#check @TopComb.relIndex_comap_of_surjective
/--
info: 'TopComb.relIndex_comap_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relIndex_comap_of_surjective

#check @TopComb.index_modEq_one_of_normalizer_le
/--
info: 'TopComb.index_modEq_one_of_normalizer_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.index_modEq_one_of_normalizer_le

#check @TopComb.sylow_normal_of_prime_index
/--
info: 'TopComb.sylow_normal_of_prime_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sylow_normal_of_prime_index

#check @TopComb.isSupersolvable_of_prime_relIndex
/--
info: 'TopComb.isSupersolvable_of_prime_relIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSupersolvable_of_prime_relIndex

#check @TopComb.isSupersolvable_iff_prime_relIndex
/--
info: 'TopComb.isSupersolvable_iff_prime_relIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSupersolvable_iff_prime_relIndex
