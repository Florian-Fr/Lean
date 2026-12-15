module

import TopComb.Embedding.Spaces
import TopComb.Embedding.Faces
import TopComb.Embedding.Bilinear
import TopComb.Embedding.HurwitzRadon
import TopComb.Embedding.Lower
import TopComb.Embedding.Upper
import TopComb.Embedding.Constraint
import TopComb.Embedding.TestMap
import TopComb.Embedding.Complexes
import TopComb.Embedding.ProjectiveComplexes
import TopComb.Embedding.MomentCurve
import TopComb.Embedding.Transfer
import TopComb.Embedding.Configuration
import TopComb.Embedding.ProjectivePlanes
import TopComb.Embedding.ProjectivePlaneSeven
import TopComb.Embedding.Immersion
import TopComb.Embedding.HemiIcosahedron
import TopComb.Embedding.BilinearSum
import TopComb.Embedding.Schlegel
import TopComb.Embedding.KuehnelBanchoff.Map
import TopComb.Index.Joined

/-!
# Axiom audit of embedding spaces and antipodal constraints

Checks the reusable results formalized for arXiv:2010.11996: polynomial bilinear maps,
continuous families of embeddings, configuration and constraint maps, mixed coindex
obstructions, finite-complex colorings, and explicit Euclidean embeddings and
almost-embeddings. Each guarded axiom report excludes assumptions beyond Lean's standard logical
axioms.

Run with `lake env lean -DwarningAsError=true Audit/Embedding.lean` from `lib/`.
The imports name the relevant modules individually.
-/

/-! ## Embedding spaces and reflected families -/

#check TopComb.Embedding.mem_emb_iff_injective

/--
info: 'TopComb.Embedding.mem_emb_iff_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.mem_emb_iff_injective

#check TopComb.Embedding.continuous_embFlip

/--
info: 'TopComb.Embedding.continuous_embFlip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.continuous_embFlip

#check TopComb.Embedding.continuous_aembFlip

/--
info: 'TopComb.Embedding.continuous_aembFlip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.continuous_aembFlip

#check TopComb.Embedding.embFlip_involutive

/--
info: 'TopComb.Embedding.embFlip_involutive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.embFlip_involutive

#check TopComb.Embedding.aembFlip_involutive

/--
info: 'TopComb.Embedding.aembFlip_involutive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.aembFlip_involutive

#check TopComb.Embedding.coindexGE_emb_iff

/--
info: 'TopComb.Embedding.coindexGE_emb_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.coindexGE_emb_iff

#check TopComb.Embedding.coindexGE_aemb_iff

/--
info: 'TopComb.Embedding.coindexGE_aemb_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.coindexGE_aemb_iff

#check TopComb.Embedding.coindexGE_aemb_of_emb

/--
info: 'TopComb.Embedding.coindexGE_aemb_of_emb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.coindexGE_aemb_of_emb

#check TopComb.Embedding.mem_aemb_iff_disjoint_faces

/--
info: 'TopComb.Embedding.mem_aemb_iff_disjoint_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.mem_aemb_iff_disjoint_faces

/-! ## Nonsingular polynomial and scalar multiplication -/

#check TopComb.Embedding.polynomialBilinear_nonsingular

/--
info: 'TopComb.Embedding.polynomialBilinear_nonsingular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.polynomialBilinear_nonsingular

#check TopComb.Embedding.exists_nonsingular_polynomial

/--
info: 'TopComb.Embedding.exists_nonsingular_polynomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.exists_nonsingular_polynomial

#check TopComb.Embedding.complexPolynomialBilinear_nonsingular

/--
info: 'TopComb.Embedding.complexPolynomialBilinear_nonsingular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.complexPolynomialBilinear_nonsingular

#check TopComb.Embedding.exists_nonsingular_complex

/--
info: 'TopComb.Embedding.exists_nonsingular_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.exists_nonsingular_complex

#check TopComb.Embedding.scalarBilinear_nonsingular

/--
info: 'TopComb.Embedding.scalarBilinear_nonsingular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.scalarBilinear_nonsingular

#check TopComb.Embedding.exists_nonsingular_scalar

/--
info: 'TopComb.Embedding.exists_nonsingular_scalar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.exists_nonsingular_scalar

#check TopComb.Embedding.Nonsingular.injective_left

/--
info: 'TopComb.Embedding.Nonsingular.injective_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.Nonsingular.injective_left

#check TopComb.Embedding.Nonsingular.injective_right

/--
info: 'TopComb.Embedding.Nonsingular.injective_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.Nonsingular.injective_right

#check TopComb.Embedding.continuous_bilinear

/--
info: 'TopComb.Embedding.continuous_bilinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.continuous_bilinear

/-! ## Lower bounds and configuration obstructions -/

#check TopComb.Embedding.coindexGE_emb_of_skewLinear

/--
info: 'TopComb.Embedding.coindexGE_emb_of_skewLinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.coindexGE_emb_of_skewLinear

#check TopComb.Embedding.coindexGE_emb_of_bilinear

/--
info: 'TopComb.Embedding.coindexGE_emb_of_bilinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.coindexGE_emb_of_bilinear

#check TopComb.Embedding.coindexGE_emb_of_dimension

/--
info: 'TopComb.Embedding.coindexGE_emb_of_dimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.coindexGE_emb_of_dimension

#check TopComb.Embedding.coindexGE_aemb_mono

/--
info: 'TopComb.Embedding.coindexGE_aemb_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.coindexGE_aemb_mono

#check TopComb.Embedding.coindexGE_aemb_of_bilinear

/--
info: 'TopComb.Embedding.coindexGE_aemb_of_bilinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.coindexGE_aemb_of_bilinear

#check TopComb.Embedding.simplexSpaceEmbedding_isEmbedding

/--
info: 'TopComb.Embedding.simplexSpaceEmbedding_isEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.simplexSpaceEmbedding_isEmbedding

#check TopComb.Embedding.not_coindexGE_emb_of_configuration

/--
info: 'TopComb.Embedding.not_coindexGE_emb_of_configuration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.not_coindexGE_emb_of_configuration

#check TopComb.Embedding.not_coindexGE_aemb_of_configuration

/--
info: 'TopComb.Embedding.not_coindexGE_aemb_of_configuration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.not_coindexGE_aemb_of_configuration

/-! ## Kneser colorings and constraint maps -/

#check TopComb.Embedding.nonfacePolynomial_eq_zero_iff

/--
info: 'TopComb.Embedding.nonfacePolynomial_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.nonfacePolynomial_eq_zero_iff

#check TopComb.Embedding.nonfacePolynomial_eq_zero_of_intersecting

/--
info: 'TopComb.Embedding.nonfacePolynomial_eq_zero_of_intersecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.nonfacePolynomial_eq_zero_of_intersecting

#check TopComb.Embedding.exists_constraint_map

/--
info: 'TopComb.Embedding.exists_constraint_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.exists_constraint_map

/-! ## Mixed test maps and coindex bounds -/

#check TopComb.Embedding.exists_equivariant_extension

/--
info: 'TopComb.Embedding.exists_equivariant_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.exists_equivariant_extension

#check TopComb.Embedding.exists_zero_constraint_difference

/--
info: 'TopComb.Embedding.exists_zero_constraint_difference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.exists_zero_constraint_difference

#check TopComb.Embedding.aemb_coindex_obstruction

/--
info: 'TopComb.Embedding.aemb_coindex_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.aemb_coindex_obstruction

#check TopComb.Embedding.aemb_coindex_obstruction_of_coloring

/--
info: 'TopComb.Embedding.aemb_coindex_obstruction_of_coloring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.aemb_coindex_obstruction_of_coloring

#check TopComb.Embedding.emb_coindex_obstruction_of_coloring

/--
info: 'TopComb.Embedding.emb_coindex_obstruction_of_coloring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.emb_coindex_obstruction_of_coloring

/-! ## Skeleton and triple-join colorings and embeddings -/

#check TopComb.Embedding.skeleton_kneser_colorable

/--
info: 'TopComb.Embedding.skeleton_kneser_colorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.skeleton_kneser_colorable

#check TopComb.Embedding.threeJoin_kneser_colorable

/--
info: 'TopComb.Embedding.threeJoin_kneser_colorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.threeJoin_kneser_colorable

#check TopComb.Embedding.threeJoin_eq_rainbowComplex

/--
info: 'TopComb.Embedding.threeJoin_eq_rainbowComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.threeJoin_eq_rainbowComplex

#check TopComb.Embedding.skeletonEmbedding_isEmbedding

/--
info: 'TopComb.Embedding.skeletonEmbedding_isEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.skeletonEmbedding_isEmbedding

#check TopComb.Embedding.threeJoinEmbedding_isEmbedding

/--
info: 'TopComb.Embedding.threeJoinEmbedding_isEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.threeJoinEmbedding_isEmbedding

/-! ## Finite projective complexes -/

#check TopComb.Embedding.rp2Six_complementarity

/--
info: 'TopComb.Embedding.rp2Six_complementarity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.rp2Six_complementarity

#check TopComb.Embedding.cp2Nine_complementarity

/--
info: 'TopComb.Embedding.cp2Nine_complementarity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.cp2Nine_complementarity

#check TopComb.Embedding.rp2Six_face_counts

/--
info: 'TopComb.Embedding.rp2Six_face_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.rp2Six_face_counts

#check TopComb.Embedding.cp2Nine_face_counts

/--
info: 'TopComb.Embedding.cp2Nine_face_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.cp2Nine_face_counts

#check TopComb.Embedding.cp2Nine_three_neighborly

/--
info: 'TopComb.Embedding.cp2Nine_three_neighborly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.cp2Nine_three_neighborly

#check TopComb.Embedding.nonfaces_intersecting_of_complementarity

/--
info: 'TopComb.Embedding.nonfaces_intersecting_of_complementarity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.nonfaces_intersecting_of_complementarity

#check TopComb.Embedding.rp2Six_nonfaces_colorable_one

/--
info: 'TopComb.Embedding.rp2Six_nonfaces_colorable_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.rp2Six_nonfaces_colorable_one

#check TopComb.Embedding.cp2Nine_nonfaces_colorable_one

/--
info: 'TopComb.Embedding.cp2Nine_nonfaces_colorable_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.cp2Nine_nonfaces_colorable_one

#check TopComb.Embedding.card_add_card_le_of_complementarity

/--
info: 'TopComb.Embedding.card_add_card_le_of_complementarity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.card_add_card_le_of_complementarity

#check TopComb.Embedding.rp2Six_disjoint_card

/--
info: 'TopComb.Embedding.rp2Six_disjoint_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.rp2Six_disjoint_card

#check TopComb.Embedding.cp2Nine_disjoint_card

/--
info: 'TopComb.Embedding.cp2Nine_disjoint_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.cp2Nine_disjoint_card

/-! ## Path components -/

#check TopComb.coindexGE_one_iff

/--
info: 'TopComb.coindexGE_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coindexGE_one_iff

/-! ## Hurwitz–Radon and division-algebra constructions -/

#check TopComb.Embedding.sumOfSquaresBilinear_norm

/--
info: 'TopComb.Embedding.sumOfSquaresBilinear_norm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.sumOfSquaresBilinear_norm

#check TopComb.Embedding.sumOfSquaresBilinear_nonsingular

/--
info: 'TopComb.Embedding.sumOfSquaresBilinear_nonsingular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.sumOfSquaresBilinear_nonsingular

#check TopComb.Embedding.exists_nonsingular_radonHurwitz

/--
info: 'TopComb.Embedding.exists_nonsingular_radonHurwitz' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.exists_nonsingular_radonHurwitz

#check TopComb.Embedding.exists_nonsingular_of_clifford_dvd

/--
info: 'TopComb.Embedding.exists_nonsingular_of_clifford_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.exists_nonsingular_of_clifford_dvd

#check TopComb.Embedding.exists_nonsingular_complex_multiple

/--
info: 'TopComb.Embedding.exists_nonsingular_complex_multiple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.exists_nonsingular_complex_multiple

#check TopComb.Embedding.exists_nonsingular_quaternion_multiple

/--
info: 'TopComb.Embedding.exists_nonsingular_quaternion_multiple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.exists_nonsingular_quaternion_multiple

#check TopComb.Embedding.exists_nonsingular_octonion_multiple

/--
info: 'TopComb.Embedding.exists_nonsingular_octonion_multiple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.exists_nonsingular_octonion_multiple

/-! ## Almost-embeddings on the stretched moment curve -/

#check TopComb.Embedding.momentCurveMap_mem_aemb

/--
info: 'TopComb.Embedding.momentCurveMap_mem_aemb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.momentCurveMap_mem_aemb

#check TopComb.Embedding.momentCurveMap_eq_of_card_le

/--
info: 'TopComb.Embedding.momentCurveMap_eq_of_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.momentCurveMap_eq_of_card_le

#check TopComb.Embedding.momentCurveMap_injective

/--
info: 'TopComb.Embedding.momentCurveMap_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.momentCurveMap_injective

#check TopComb.Embedding.momentCurveMap_isEmbedding

/--
info: 'TopComb.Embedding.momentCurveMap_isEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.momentCurveMap_isEmbedding

/-! ## Transfers between embedding spaces -/

#check TopComb.Embedding.coindexGE_emb_mono

/--
info: 'TopComb.Embedding.coindexGE_emb_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.coindexGE_emb_mono

#check TopComb.Embedding.coindexGE_emb_of_isEmbedding

/--
info: 'TopComb.Embedding.coindexGE_emb_of_isEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.coindexGE_emb_of_isEmbedding

#check TopComb.Embedding.coindexGE_aemb_of_injective

/--
info: 'TopComb.Embedding.coindexGE_aemb_of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.coindexGE_aemb_of_injective

#check TopComb.Embedding.coindexGE_aemb_of_disjoint

/--
info: 'TopComb.Embedding.coindexGE_aemb_of_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.coindexGE_aemb_of_disjoint

#check TopComb.Embedding.ne_of_disjoint_of_injective

/--
info: 'TopComb.Embedding.ne_of_disjoint_of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.ne_of_disjoint_of_injective

#check TopComb.Embedding.embFlip_fixedPoint_iff

/--
info: 'TopComb.Embedding.embFlip_fixedPoint_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.embFlip_fixedPoint_iff

/-! ## Configuration spaces and the height obstruction -/

#check TopComb.Embedding.not_coindexGE_emb_of_heightGE

/--
info: 'TopComb.Embedding.not_coindexGE_emb_of_heightGE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.not_coindexGE_emb_of_heightGE

#check TopComb.Embedding.coindexGE_config2_of_sphere

/--
info: 'TopComb.Embedding.coindexGE_config2_of_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.coindexGE_config2_of_sphere

#check TopComb.Embedding.exists_sphere_map_of_chartedSpace

/--
info: 'TopComb.Embedding.exists_sphere_map_of_chartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.exists_sphere_map_of_chartedSpace

#check TopComb.Embedding.heightGE_config2_of_chartedSpace

/--
info: 'TopComb.Embedding.heightGE_config2_of_chartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.heightGE_config2_of_chartedSpace

/-! ## The real projective plane in R^4 -/

#check TopComb.Embedding.rp2Embedding_injective

/--
info: 'TopComb.Embedding.rp2Embedding_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.rp2Embedding_injective

#check TopComb.Embedding.rp2Embedding_isEmbedding

/--
info: 'TopComb.Embedding.rp2Embedding_isEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.rp2Embedding_isEmbedding

/-! ## Spaces of immersions -/

#check TopComb.Embedding.continuous_immFlip

/--
info: 'TopComb.Embedding.continuous_immFlip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.continuous_immFlip

#check TopComb.Embedding.immFlip_involutive

/--
info: 'TopComb.Embedding.immFlip_involutive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.immFlip_involutive

#check TopComb.Embedding.exists_skewLinear_of_coindexGE_imm

/--
info: 'TopComb.Embedding.exists_skewLinear_of_coindexGE_imm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.exists_skewLinear_of_coindexGE_imm

#check TopComb.Embedding.coindexGE_imm_of_skewLinear

/--
info: 'TopComb.Embedding.coindexGE_imm_of_skewLinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.coindexGE_imm_of_skewLinear

/-! ## The six-vertex complex and ℝP²: continuous injection and homeomorphism -/

#check TopComb.Embedding.hemiIcosahedronMap_injective

/--
info: 'TopComb.Embedding.hemiIcosahedronMap_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.hemiIcosahedronMap_injective

#check TopComb.Embedding.hemiIcosahedronMap_surjective
/--
info: 'TopComb.Embedding.hemiIcosahedronMap_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.hemiIcosahedronMap_surjective

#check TopComb.Embedding.hemiIcosahedronHomeomorph
/--
info: 'TopComb.Embedding.hemiIcosahedronHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.hemiIcosahedronHomeomorph

/-! ## Embedding of ℂP² into ℝ⁸ -/

#check TopComb.Embedding.cp2Embedding_isEmbedding

/--
info: 'TopComb.Embedding.cp2Embedding_isEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.cp2Embedding_isEmbedding

#check TopComb.Embedding.cp2Embedding7_injective

/--
info: 'TopComb.Embedding.cp2Embedding7_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.cp2Embedding7_injective

#check TopComb.Embedding.cp2Embedding7_isEmbedding

/--
info: 'TopComb.Embedding.cp2Embedding7_isEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.cp2Embedding7_isEmbedding

/-! ## Restrictions and direct sums of nonsingular bilinear maps -/

#check TopComb.Embedding.exists_nonsingular_mono

/--
info: 'TopComb.Embedding.exists_nonsingular_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.exists_nonsingular_mono

#check TopComb.Embedding.exists_nonsingular_flip

/--
info: 'TopComb.Embedding.exists_nonsingular_flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.exists_nonsingular_flip

#check TopComb.Embedding.exists_nonsingular_sum

/--
info: 'TopComb.Embedding.exists_nonsingular_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.exists_nonsingular_sum

#check TopComb.Embedding.exists_nonsingular_mul

/--
info: 'TopComb.Embedding.exists_nonsingular_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.exists_nonsingular_mul

/-! ## Complexes of codimension two in a simplex boundary -/

#check TopComb.Embedding.differenceMap_isEmbedding

/--
info: 'TopComb.Embedding.differenceMap_isEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.differenceMap_isEmbedding

#check TopComb.Embedding.exists_isEmbedding_of_card_le

/--
info: 'TopComb.Embedding.exists_isEmbedding_of_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.exists_isEmbedding_of_card_le

/-! ## A continuous map `|Σ_{ℂP²}| → ℂP²` after Kühnel and Banchoff -/

#check TopComb.Embedding.KuehnelBanchoff.torus_certificate

/--
info: 'TopComb.Embedding.KuehnelBanchoff.torus_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.KuehnelBanchoff.torus_certificate

#check TopComb.Embedding.KuehnelBanchoff.u_ne_of_disjoint

/--
info: 'TopComb.Embedding.KuehnelBanchoff.u_ne_of_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.KuehnelBanchoff.u_ne_of_disjoint

#check TopComb.Embedding.KuehnelBanchoff.u_ne_or_ne_of_disjoint_C

/--
info: 'TopComb.Embedding.KuehnelBanchoff.u_ne_or_ne_of_disjoint_C' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.KuehnelBanchoff.u_ne_or_ne_of_disjoint_C

#check TopComb.Embedding.KuehnelBanchoff.u_cocycle

/--
info: 'TopComb.Embedding.KuehnelBanchoff.u_cocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.KuehnelBanchoff.u_cocycle

#check TopComb.Embedding.KuehnelBanchoff.continuousOn_g

/--
info: 'TopComb.Embedding.KuehnelBanchoff.continuousOn_g' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.KuehnelBanchoff.continuousOn_g

#check TopComb.Embedding.KuehnelBanchoff.g_ne

/--
info: 'TopComb.Embedding.KuehnelBanchoff.g_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.KuehnelBanchoff.g_ne

#check TopComb.Embedding.KuehnelBanchoff.kuehnelBanchoffMap

/--
info: 'TopComb.Embedding.KuehnelBanchoff.kuehnelBanchoffMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.KuehnelBanchoff.kuehnelBanchoffMap

#check TopComb.Embedding.KuehnelBanchoff.kuehnelBanchoffMap_ne

/--
info: 'TopComb.Embedding.KuehnelBanchoff.kuehnelBanchoffMap_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Embedding.KuehnelBanchoff.kuehnelBanchoffMap_ne
