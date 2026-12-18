module

import TopComb.TransformationGroups.CodimensionOneNoncompact

/-! # Axiom audit of the library: orbits of codimension one

Prints the results of `TopComb.TransformationGroups.CodimensionOne` (the boundary of the orbit
space in codimension one), `TopComb.TransformationGroups.CodimensionOneSection` (cross sections
and rays) and `TopComb.TransformationGroups.CodimensionOneNoncompact` (Theorem IV.8.1), from
Section IV.8 of Bredon's *Introduction to Compact Transformation Groups*, and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CodimensionOne.lean`. -/

#check TopComb.mem_manifoldBoundary_euclideanHalfSpace
/-- info: 'TopComb.mem_manifoldBoundary_euclideanHalfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_manifoldBoundary_euclideanHalfSpace

#check TopComb.notMem_manifoldBoundary_euclideanSpace
/-- info: 'TopComb.notMem_manifoldBoundary_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.notMem_manifoldBoundary_euclideanSpace

#check TopComb.IsLocallyEuclideanAt.notMem_manifoldBoundary
/-- info: 'TopComb.IsLocallyEuclideanAt.notMem_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyEuclideanAt.notMem_manifoldBoundary

#check TopComb.subsingleton_orthogonalSphere_quotient
/-- info: 'TopComb.subsingleton_orthogonalSphere_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_orthogonalSphere_quotient

#check TopComb.exists_homeomorph_euclideanHalfSpace_orthogonal
/-- info: 'TopComb.exists_homeomorph_euclideanHalfSpace_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_euclideanHalfSpace_orthogonal

#check TopComb.mk_mem_manifoldBoundary_iff
/-- info: 'TopComb.mk_mem_manifoldBoundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_manifoldBoundary_iff

#check TopComb.isManifoldWithBoundaryOfDim_and_mk_mem_manifoldBoundary_iff
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_and_mk_mem_manifoldBoundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_and_mk_mem_manifoldBoundary_iff

#check TopComb.orbitSpace_codimOne_cases
/-- info: 'TopComb.orbitSpace_codimOne_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSpace_codimOne_cases

#check TopComb.exists_section_stabilizer_eq
/-- info: 'TopComb.exists_section_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_stabilizer_eq

#check TopComb.cosetSection_mk
/-- info: 'TopComb.cosetSection_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetSection_mk

#check TopComb.cosetSection_smul
/-- info: 'TopComb.cosetSection_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetSection_smul

#check TopComb.isHomeomorph_cosetSection
/-- info: 'TopComb.isHomeomorph_cosetSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomeomorph_cosetSection

#check TopComb.exists_ray
/-- info: 'TopComb.exists_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ray

#check TopComb.twistedProductTopHomeomorph
/-- info: 'TopComb.twistedProductTopHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedProductTopHomeomorph

#check TopComb.twistedProductTopHomeomorph_mk
/-- info: 'TopComb.twistedProductTopHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedProductTopHomeomorph_mk

#check TopComb.twistedProductTopHomeomorph_smul
/-- info: 'TopComb.twistedProductTopHomeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedProductTopHomeomorph_smul

#check TopComb.eq_top_of_retract_euclideanSpace
/-- info: 'TopComb.eq_top_of_retract_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_top_of_retract_euclideanSpace

#check TopComb.exists_prod_homeomorph_of_forall_isPrincipalOrbit
/-- info: 'TopComb.exists_prod_homeomorph_of_forall_isPrincipalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_prod_homeomorph_of_forall_isPrincipalOrbit

#check TopComb.nnrealHomeomorphIci
/-- info: 'TopComb.nnrealHomeomorphIci' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nnrealHomeomorphIci

#check TopComb.exists_twistedProduct_of_not_isPrincipalOrbit
/-- info: 'TopComb.exists_twistedProduct_of_not_isPrincipalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_twistedProduct_of_not_isPrincipalOrbit

#check TopComb.eq_top_of_twistedProduct_homeomorph_euclideanSpace
/-- info: 'TopComb.eq_top_of_twistedProduct_homeomorph_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_top_of_twistedProduct_homeomorph_euclideanSpace

#check TopComb.eq_top_and_exists_homeomorph_of_euclideanSpace
/-- info: 'TopComb.eq_top_and_exists_homeomorph_of_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_top_and_exists_homeomorph_of_euclideanSpace
