import TopComb.Morse.IncidenceSimplicial

/-! # Axiom audit of the incidence numbers in discrete Morse theory

Prints the main results of `Morse/IncidenceMap.lean`, `Morse/IncidenceChains.lean`,
`Morse/Incidence.lean` and `Morse/IncidenceSimplicial.lean` and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DautoImplicit=false -DwarningAsError=true Audit/MorseIncidence.lean`. -/

#check TopComb.CellPoset.IsRegularPair.dim_eq
/--
info: 'TopComb.CellPoset.IsRegularPair.dim_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.IsRegularPair.dim_eq

#check TopComb.IsMorseMap
/-- info: 'TopComb.IsMorseMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMorseMap

#check TopComb.PosetMatching.IsAcyclic.hasMorseModel
/--
info: 'TopComb.PosetMatching.IsAcyclic.hasMorseModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.hasMorseModel

#check TopComb.CellPoset.incidence
/--
info: 'TopComb.CellPoset.incidence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.incidence

#check TopComb.CellPoset.incidence_mk
/--
info: 'TopComb.CellPoset.incidence_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.incidence_mk

#check TopComb.CellPoset.covBy_of_incidence_ne_zero
/--
info: 'TopComb.CellPoset.covBy_of_incidence_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.covBy_of_incidence_ne_zero

#check TopComb.CellPoset.IsRegularPair.isUnit_incidence
/--
info: 'TopComb.CellPoset.IsRegularPair.isUnit_incidence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.IsRegularPair.isUnit_incidence

#check TopComb.CellPoset.weight_boundary
/--
info: 'TopComb.CellPoset.weight_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.weight_boundary

#check TopComb.CellPoset.isDifferential_boundary
/--
info: 'TopComb.CellPoset.isDifferential_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.isDifferential_boundary

#check TopComb.IsMorseMap.isCellular
/--
info: 'TopComb.IsMorseMap.isCellular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMorseMap.isCellular

#check TopComb.IsMorseMap.cellPosetEquiv
/--
info: 'TopComb.IsMorseMap.cellPosetEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMorseMap.cellPosetEquiv

#check TopComb.IsMorseMap.totalDifferential_eq_morseDifferential
/--
info: 'TopComb.IsMorseMap.totalDifferential_eq_morseDifferential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMorseMap.totalDifferential_eq_morseDifferential

#check TopComb.PosetMatching.finsum_isAlternatingPath_eq_finsum_sigma
/--
info: 'TopComb.PosetMatching.finsum_isAlternatingPath_eq_finsum_sigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.finsum_isAlternatingPath_eq_finsum_sigma

#check TopComb.CellPoset.IsRegularPair.incidence_mul_self
/--
info: 'TopComb.CellPoset.IsRegularPair.incidence_mul_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.IsRegularPair.incidence_mul_self

#check TopComb.PosetMatching.IsAcyclic.isMorse_boundary
/--
info: 'TopComb.PosetMatching.IsAcyclic.isMorse_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.isMorse_boundary

#check TopComb.IsMorseMap.incidence_eq
/--
info: 'TopComb.IsMorseMap.incidence_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMorseMap.incidence_eq

#check TopComb.IsMorseMap.incidence_eq_finsum_sigma
/--
info: 'TopComb.IsMorseMap.incidence_eq_finsum_sigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMorseMap.incidence_eq_finsum_sigma

#check TopComb.IsMorseMap.incidence_eq_finsum_of_mul_self
/--
info: 'TopComb.IsMorseMap.incidence_eq_finsum_of_mul_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMorseMap.incidence_eq_finsum_of_mul_self

#check TopComb.IsMorseMap.isoMorseComplex
/--
info: 'TopComb.IsMorseMap.isoMorseComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMorseMap.isoMorseComplex

#check TopComb.PosetMatching.IsAcyclic.exists_isMorseMap
/--
info: 'TopComb.PosetMatching.IsAcyclic.exists_isMorseMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.exists_isMorseMap

#check TopComb.CellPoset.singularHomologyIsoMorseComplex
/--
info: 'TopComb.CellPoset.singularHomologyIsoMorseComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.singularHomologyIsoMorseComplex

#check TopComb.PosetMatching.finsum_pathWeight_comap_symm
/--
info: 'TopComb.PosetMatching.finsum_pathWeight_comap_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.finsum_pathWeight_comap_symm

#check TopComb.incidence_ofFace
/-- info: 'TopComb.incidence_ofFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.incidence_ofFace

#check TopComb.PosetMatching.finsum_simplexIncidence_cast
/--
info: 'TopComb.PosetMatching.finsum_simplexIncidence_cast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.finsum_simplexIncidence_cast

#check TopComb.PosetMatching.IsAcyclic.exists_cwComplex_incidence_realization
/--
info: 'TopComb.PosetMatching.IsAcyclic.exists_cwComplex_incidence_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.exists_cwComplex_incidence_realization
