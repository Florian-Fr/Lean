# Lower bounds on the g-numbers of spheres without large missing faces

Isabella Novik, Hailun Zheng, *Lower bounds on the g-numbers of spheres without large missing
faces*, preprint (2026).

Source: arXiv:2604.16905 — https://arxiv.org/abs/2604.16905

Formalized in this collection; the authors of the paper were not involved.

A missing face of a simplicial complex is a set of vertices that is not a face although all its
proper subsets are faces. The g-numbers of a triangulated sphere measure how far its face numbers
are above the smallest possible values. If the missing faces have small dimension, the g-numbers are
bounded below by multiples of the independence number of the graph and by the number of vertices. An
initial segment of the g-numbers is the Hilbert function of a level algebra, which gives further
inequalities. Joins of three boundaries of simplices are examples for two conjectures on affine
stresses. Corollaries 2.4, 2.7, 2.10 (the first statement), 3.4, 6.2, 6.5, 6.6, 6.9 and 6.11, Lemmas
2.6, 2.9 and 4.3 to 4.5, Propositions 3.6, 4.1, 4.2, 4.6 and 6.1, Theorems 4.7, 5.1, 5.3 and 5.4,
Example 6.8, and Theorem 2.5, which the paper quotes from Nevo and Novinsky. Spheres are homology
spheres over a field of characteristic two. Corollaries 3.4 and 6.2 and Proposition 6.1 are proved
for generic linear forms over a field of characteristic two in place of the real numbers.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Corollary 2.4 | `TopComb.GNumbers.IsSphereInClass.one_le_gNumber` | proved | If i ≤ d/2 and all missing faces of a sphere of dimension d − 1 have dimension at most d − i, then g_i ≥ 1. |
| Theorem 2.5 for d = 4 | `TopComb.GNumbers.IsSphereInClass.gNumber_two_eq_one_iff` | proved | A sphere of dimension three without missing faces of dimension greater than two has g₂ = 1 if and only if it is the join of a cycle and the boundary of a triangle. |
| Theorem 2.5 for d ≥ 5 | `TopComb.OneStress.nevo_novinsky` | proved | If d ≥ 5 and a sphere of dimension d − 1 without missing faces of dimension greater than d − 2 has g₂ = 1, then it is the join of the boundaries of two simplices with at least three vertices each, or the join of a cycle and the boundary of a simplex with d − 1 vertices. |
| Theorem 2.5 for d ≥ 5, d + 2 vertices | `TopComb.OneStress.Prime.boundary_join` | proved | Such a sphere with exactly d + 2 vertices is the join of the boundaries of two simplices with at least three vertices each. |
| Lemma 2.6 | `TopComb.GNumbers.sum_gNumber_link` | proved | The sum of the numbers g_k of all vertex links is (k + 1) g_{k+1} + (d + 1 − k) g_k, for every finite complex. |
| Corollary 2.7 | `TopComb.GNumbers.faceCount_zero_le_mul_gNumber` | proved | If k ≥ 1 and all missing faces of a sphere of dimension 2k have dimension at most k, then f₀ ≤ (k + 2) g_k. |
| Corollary 2.7 for k = 2 | `TopComb.GNumbers.faceCount_zero_le_four_mul_gNumber` | proved | A sphere of dimension four without missing faces of dimension greater than two satisfies f₀ ≤ 4 g₂. |
| Lemma 2.9 | `TopComb.GNumbers.sum_gammaNumber_link_of_isGorensteinStar` | proved | For a sphere of dimension d − 1 the sum of the numbers γ_i of all vertex links is (i + 1) γ_{i+1} + (2d − 4i) γ_i. |
| Section 2.4, γ-numbers | `TopComb.GNumbers.isGammaVector_gammaNumber_of_isGorensteinStar` | proved | The h-polynomial of a sphere of dimension d − 1 is the sum of the polynomials γ_k t^k (1 + t)^(d − 2k). |
| Corollary 2.10, first statement | `TopComb.GNumbers.gammaNumber_nonneg_of_forall` | proved | If γ_k ≥ 0 for all flag spheres of dimension 2k − 1, then γ_k ≥ 0 for all flag spheres of dimension 2k. |
| Corollary 2.10, flag spheres of dimension five | `TopComb.GNumbers.three_mul_gammaNumber_add_nonneg_of_forall` | proved-weaker | If γ₂ ≥ 0 for all flag spheres of dimension three, then 3γ₃ + 4γ₂ ≥ 0 for all flag spheres of dimension five. |
| Theorem 3.2 in characteristic two | `TopComb.GNumbers.finrank_stressPiece` | proved | For a sphere of dimension d − 1 and i ≤ d/2 the part of degree i of the quotient of the face ring by d + 1 generic linear forms has dimension g_i. |
| Lemma 3.3, dimensions | `TopComb.GNumbers.finrank_stressPiece_closedStar` | proved-weaker | The spaces of affine i-stresses on the star of a face and on its link have the same dimension, for functionals over a generic field. |
| Corollary 3.4 in characteristic two | `TopComb.GNumbers.exists_functional_closedStar` | proved | If the link of a face τ has a nonzero affine i-stress, then there is one functional on the star of τ that is not zero on any product of i different vertices of τ. |
| Proposition 3.6 | `TopComb.GNumbers.IsSphereInClass.indepNum_le_gNumber` | proved | If 1 ≤ i ≤ (d − 1)/2 and all missing faces of a sphere of dimension d − 1 have dimension at most d − i − 1, then g_i is at least the independence number of the graph. |
| Section 4.1, contraction of an edge | `TopComb.GNumbers.isGorensteinStar_map_contractTo` | proved | The contraction of an edge that is contained in no missing face of a homology sphere gives a homology sphere of the same dimension. |
| Section 4.1, division of a sphere | `TopComb.GNumbers.exists_isSphereInClass_of_boundaryJoin` | proved | In a sphere of the class S(2, 4) an induced join of the boundaries of two triangles is the link of a vertex, or the sphere is divided into two smaller spheres of the class with the printed formulas for f₀ and g₂. |
| Proposition 4.1 | `TopComb.GNumbers.le_gNumber_two_of_forall_isReduced` | proved | Let λ ≤ 1. If g₂ ≥ λ f₀ − (8λ − 2) holds for all reduced spheres of the class S(2, 4), then it holds for all spheres of the class. |
| Lemma 4.3 | `TopComb.GNumbers.IsReduced.exists_isMissingFace_of_mem_cycle` | proved | Let the link of v be the join of a triangle boundary and a cycle with more than three vertices. If u is in the cycle and its link has g₂ = 1, then the edge vu is in a missing triangle that gives an induced join of two triangle boundaries. |
| Proposition 4.2 | `TopComb.GNumbers.IsReduced.two_le_gNumber_link` | proved | In a reduced sphere with more than eight vertices every neighbor of a vertex whose link has g₂ = 1 has a link with g₂ ≥ 2. |
| Lemma 4.4 | `TopComb.GNumbers.IsReduced.false_of_mem_cycle_of_faceCount_eq_three` | proved | The case of Proposition 4.2 in which the link of the vertex is the join of two cycles with three vertices. |
| Lemma 4.5, vertices of the cycle | `TopComb.GNumbers.IsReduced.false_of_mem_cycle` | proved | The case of a neighbor in a cycle with more than three vertices. |
| Lemma 4.5, vertices of the triangle | `TopComb.GNumbers.false_of_mem_triangle` | proved | The case of a neighbor in the triangle, if the cycle has more than three vertices. |
| Proposition 4.6 | `TopComb.GNumbers.IsReduced.two_mul_faceCount_zero_le` | proved | A reduced sphere of the class S(2, 4) with more than eight vertices satisfies 5 g₂ ≥ 2 f₀. |
| Theorem 4.7 | `TopComb.GNumbers.IsSphereInClass.two_fifths_mul_faceCount_zero_sub_le` | proved | A sphere of dimension four without missing faces of dimension greater than two satisfies g₂ ≥ (2/5) f₀ − 6/5. |
| Theorem 4.7 in terms of g₁ | `TopComb.GNumbers.IsSphereInClass.two_fifths_mul_gNumber_one_add_le` | proved | The same bound in the form g₂ ≥ (2/5) g₁ + (6/5) g₀. |
| Theorem 5.1 (1) | `TopComb.GNumbers.mul_indepNum_le_gNumber_two` | proved | A flag normal pseudomanifold of dimension d − 1 with d ≥ 5 satisfies g₂ ≥ (d − 4) α, where α is the independence number of its graph. |
| Theorem 5.1 (1), number of vertices | `TopComb.GNumbers.sqrt_mul_faceCount_zero_le_gNumber_two` | proved | The lower bound for g₂ as a multiple of f₀, with the constant of the paper. |
| Remark 5.2 | `TopComb.GNumbers.exists_tendsto_half_sub_mul_faceCount_zero_le_gNumber_two` | proved | There are numbers δ(d) that tend to zero as d grows such that g₂ ≥ (1/2 − δ(d))f₀ for all flag normal pseudomanifolds of dimension d − 1 ≥ 4. |
| Remark 5.2, explicit form | `TopComb.GNumbers.half_sub_mul_faceCount_zero_le_gNumber_two` | proved | One can take δ(d) = 5/d. |
| Theorem 2.1 for complexes | `TopComb.GNumbers.sq_faceCount_zero_le` | proved | The bound of Turán for the graph of a complex: f₀² ≤ α (f₀ + 2 f₁). |
| Theorem 5.1 (2) | `TopComb.GNumbers.IsSphereInClass.mul_indepNum_le_gNumber` | proved | A flag sphere of dimension d − 1 satisfies g_i ≥ (d − 2i) α for 2 ≤ i ≤ (d − 1)/2. |
| Theorem 5.3 | `TopComb.GNumbers.IsSphereInClass.two_mul_indepNum_le_gNumber` | proved | If 2 ≤ i ≤ d/3 and all missing faces of a sphere of dimension d − 1 have dimension at most ⌊(d − 1)/2⌋ − 1 and at most d − 2i, then g_i ≥ 2α. |
| Theorem 5.4 | `TopComb.GNumbers.exists_mul_rpow_le_gNumber` | proved | For every k ≥ 2 there is a constant c > 0 such that g_{k+1} is at least c times the printed power of f_{k−1}, for all d ≥ 3(k + 1) and all spheres of the class S(d − 2 − 2k, d − 1) with sufficiently many vertices. |
| Theorem 5.4 with explicit constants | `TopComb.GNumbers.IsSphereInClass.mul_rpow_le_gNumber` | proved | The same bound with an explicit constant and an explicit number of vertices. |
| Proposition 6.1 in characteristic two, equality | `TopComb.GNumbers.finrank_soclePiece_eq` | proved | For k < ⌊(d − 1)/2⌋ the part of degree k of the socle has dimension equal to the number of missing faces of dimension d − k. |
| Proposition 6.1 in characteristic two, inequality | `TopComb.GNumbers.missingFaceCount_le_finrank_soclePiece` | proved | For k ≤ ⌊(d − 1)/2⌋ this dimension is at least the number of missing faces of dimension d − k. |
| Corollary 6.2 in characteristic two, socle | `TopComb.GNumbers.IsSphereInClass.mem_stressIdeal_of_isSocle` | proved | If all missing faces of a sphere of dimension d − 1 have dimension at most d − s and s ≤ ⌊(d − 1)/2⌋, then the socle of the quotient ring is zero in all degrees less than s. |
| Corollaries 6.2 and 6.5, level sequence | `TopComb.GNumbers.IsSphereInClass.isLevelSequence_gNumber` | proved | Under the same assumption (g₀, …, g_s) is the Hilbert function of a level algebra over a field of characteristic two. |
| Theorem 6.3 (1) | `TopComb.GNumbers.IsLevelSequence.truncate` | proved | Every initial segment of a level sequence is a level sequence. |
| Theorem 6.3 (2) | `TopComb.GNumbers.IsLevelSequence.le_mul` | proved | A level sequence satisfies ℓ_i ≤ ℓ_j ℓ_{i+j}. |
| Theorem 6.3 (3), sum of M-sequences | `TopComb.GNumbers.IsLevelSequence.exists_isMSequence_sum_reverse` | proved-weaker | The reversed level sequence is a sum of ℓ_s M-sequences. |
| Theorem 6.4, from (1) to (2) | `TopComb.GNumbers.isMSequence_sum` | proved | If a sequence is a sum of at least one M-sequence, then it is an M-sequence after its first entry is replaced by 1. |
| Theorem 6.4, from (3) to (1) | `TopComb.GNumbers.exists_isMSequence_sum_eq_finrank` | proved | The Hilbert function of a graded module that is generated in degree zero is a sum of M-sequences. |
| Corollary 6.5 (1) | `TopComb.GNumbers.IsSphereInClass.gNumber_le_mul` | proved | The g-numbers satisfy g_i ≤ g_j g_{i+j} for i + j ≤ s. |
| Corollary 6.5 (2), first sequence | `TopComb.GTheorem.exists_isMSequence_of_isGorensteinStar` | proved | The numbers g_i for i ≤ d/2 of a sphere of dimension d − 1 are an M-sequence. |
| Corollary 6.5 (2), reversed sequence | `TopComb.GNumbers.IsSphereInClass.isMSequence_gNumber_reverse` | proved | The sequence (1, g_{s−1}, …, g₁, 1) is an M-sequence. |
| Corollary 6.6 | `TopComb.GNumbers.IsSphereInClass.isLevelSequence_gNumber_two_mul` | proved | If all missing faces of a sphere of dimension 2u have dimension at most u + 1, then its g-vector is the Hilbert function of a level algebra. |
| Corollary 6.6, symmetric case | `TopComb.GNumbers.IsSphereInClass.gNumber_two_mul_symm` | proved | If in addition g_u = 1, then the g-vector is symmetric. |
| Section 3.1, stresses and the quotient ring | `TopComb.GNumbers.finrank_affineStress` | proved | For every map from the vertices to real space the space of affine i-stresses has the dimension of the part of degree i of the quotient ring. |
| Conjecture 6.7, relation to the socle | `TopComb.GNumbers.affineStress_eq_span_pderiv_iff` | proved | The affine i-stresses are spanned by the derivatives of the affine (i + 1)-stresses if and only if the socle of the quotient ring is zero in degree i. |
| Example 6.8, g-numbers | `TopComb.GNumbers.gNumber_joinBoundary` | proved | The g-numbers of the join K(u − k, 2u − 1) of three boundaries of simplices, for u ≥ 3k. |
| Example 6.8, class | `TopComb.GNumbers.isSphereInClass_joinBoundary_sub` | proved | For k ≥ 1 this join is a sphere of the class S(u − k, 2u − 1). |
| Corollary 6.9 | `TopComb.GNumbers.exists_sphere_not_isLevel` | proved | For every u ≥ 3 there is a polytopal sphere of the class S(u, 2u − 1) whose quotient ring over the real numbers is not level, for all natural and all generic embeddings. Not every affine (u − 1)-stress is a linear combination of derivatives of affine u-stresses. |
| Corollary 6.9, open condition | `TopComb.GNumbers.exists_polynomial_not_isLevel` | proved | The ring is not level for all maps of the vertices at which one fixed polynomial with rational coefficients does not vanish. |
| Corollary 6.9, generic embeddings exist | `TopComb.GNumbers.exists_algebraicIndependent_real` | proved | There are finite families of real numbers of every size that are algebraically independent over the rational numbers. |
| Corollary 6.11 | `TopComb.GNumbers.exists_polytope_face_not_participates` | proved | For every m ≥ 1 there is a simplicial polytope of dimension 4m + 2 whose boundary is in the class S(2m, 4m + 1) and that has a face of dimension 2m that participates in no affine (2m + 1)-stress. |
| Corollary 6.11, faces of the printed form | `TopComb.GNumbers.not_participates_joinVertex` | proved | For the printed polytope no face F ∪ G ∪ {v} of the printed form participates in an affine stress. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.GNumbers.IsSphereInClass.one_le_gNumber` | [Lean file](../../lib/TopComb/GNumbers/LowerBound.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsSphereInClass.gNumber_two_eq_one_iff` | [Lean file](../../lib/TopComb/GNumbers/ThreeSpheres.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.OneStress.nevo_novinsky` | [Lean file](../../lib/TopComb/OneStress/Main.lean) | [Audit](../../lib/Audit/OneStress.lean) |
| `TopComb.OneStress.Prime.boundary_join` | [Lean file](../../lib/TopComb/OneStress/Main.lean) | [Audit](../../lib/Audit/OneStress.lean) |
| `TopComb.GNumbers.sum_gNumber_link` | [Lean file](../../lib/TopComb/GNumbers/VertexSums.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.faceCount_zero_le_mul_gNumber` | [Lean file](../../lib/TopComb/GNumbers/VertexSums.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.faceCount_zero_le_four_mul_gNumber` | [Lean file](../../lib/TopComb/GNumbers/VertexSums.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.sum_gammaNumber_link_of_isGorensteinStar` | [Lean file](../../lib/TopComb/GNumbers/GammaNumbers.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.isGammaVector_gammaNumber_of_isGorensteinStar` | [Lean file](../../lib/TopComb/GNumbers/GammaNumbers.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.gammaNumber_nonneg_of_forall` | [Lean file](../../lib/TopComb/GNumbers/GammaNumbers.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.three_mul_gammaNumber_add_nonneg_of_forall` | [Lean file](../../lib/TopComb/GNumbers/GammaNumbers.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.finrank_stressPiece` | [Lean file](../../lib/TopComb/GNumbers/StressDimension.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.finrank_stressPiece_closedStar` | [Lean file](../../lib/TopComb/GNumbers/StarDimension.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.exists_functional_closedStar` | [Lean file](../../lib/TopComb/GNumbers/StarFunctionals.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsSphereInClass.indepNum_le_gNumber` | [Lean file](../../lib/TopComb/GNumbers/StarFunctionals.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.isGorensteinStar_map_contractTo` | [Lean file](../../lib/TopComb/GNumbers/SphereContraction.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.exists_isSphereInClass_of_boundaryJoin` | [Lean file](../../lib/TopComb/GNumbers/SphereDecomposition.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.le_gNumber_two_of_forall_isReduced` | [Lean file](../../lib/TopComb/GNumbers/FourSpheres.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsReduced.exists_isMissingFace_of_mem_cycle` | [Lean file](../../lib/TopComb/GNumbers/FourSpheres.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsReduced.two_le_gNumber_link` | [Lean file](../../lib/TopComb/GNumbers/FourSpheres.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsReduced.false_of_mem_cycle_of_faceCount_eq_three` | [Lean file](../../lib/TopComb/GNumbers/FourSpheres.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsReduced.false_of_mem_cycle` | [Lean file](../../lib/TopComb/GNumbers/FourSpheres.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.false_of_mem_triangle` | [Lean file](../../lib/TopComb/GNumbers/FourSpheres.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsReduced.two_mul_faceCount_zero_le` | [Lean file](../../lib/TopComb/GNumbers/FourSpheres.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsSphereInClass.two_fifths_mul_faceCount_zero_sub_le` | [Lean file](../../lib/TopComb/GNumbers/FourSpheres.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsSphereInClass.two_fifths_mul_gNumber_one_add_le` | [Lean file](../../lib/TopComb/GNumbers/FourSpheres.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.mul_indepNum_le_gNumber_two` | [Lean file](../../lib/TopComb/GNumbers/FlagPseudomanifolds.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.sqrt_mul_faceCount_zero_le_gNumber_two` | [Lean file](../../lib/TopComb/GNumbers/FlagPseudomanifolds.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.exists_tendsto_half_sub_mul_faceCount_zero_le_gNumber_two` | [Lean file](../../lib/TopComb/GNumbers/FlagPseudomanifolds.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.half_sub_mul_faceCount_zero_le_gNumber_two` | [Lean file](../../lib/TopComb/GNumbers/FlagPseudomanifolds.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.sq_faceCount_zero_le` | [Lean file](../../lib/TopComb/GNumbers/IndependenceNumber.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsSphereInClass.mul_indepNum_le_gNumber` | [Lean file](../../lib/TopComb/GNumbers/FlagSpheres.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsSphereInClass.two_mul_indepNum_le_gNumber` | [Lean file](../../lib/TopComb/GNumbers/VertexStresses.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.exists_mul_rpow_le_gNumber` | [Lean file](../../lib/TopComb/GNumbers/FaceGrowth.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsSphereInClass.mul_rpow_le_gNumber` | [Lean file](../../lib/TopComb/GNumbers/FaceGrowth.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.finrank_soclePiece_eq` | [Lean file](../../lib/TopComb/GNumbers/Socle.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.missingFaceCount_le_finrank_soclePiece` | [Lean file](../../lib/TopComb/GNumbers/Socle.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsSphereInClass.mem_stressIdeal_of_isSocle` | [Lean file](../../lib/TopComb/GNumbers/LevelSpheres.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsSphereInClass.isLevelSequence_gNumber` | [Lean file](../../lib/TopComb/GNumbers/LevelSpheres.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsLevelSequence.truncate` | [Lean file](../../lib/TopComb/GNumbers/LevelAlgebras.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsLevelSequence.le_mul` | [Lean file](../../lib/TopComb/GNumbers/LevelAlgebras.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsLevelSequence.exists_isMSequence_sum_reverse` | [Lean file](../../lib/TopComb/GNumbers/LevelAlgebras.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.isMSequence_sum` | [Lean file](../../lib/TopComb/GNumbers/SumsOfMSequences.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.exists_isMSequence_sum_eq_finrank` | [Lean file](../../lib/TopComb/GNumbers/SumsOfMSequences.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsSphereInClass.gNumber_le_mul` | [Lean file](../../lib/TopComb/GNumbers/LevelSpheres.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GTheorem.exists_isMSequence_of_isGorensteinStar` | [Lean file](../../lib/TopComb/GTheorem/Necessity.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsSphereInClass.isMSequence_gNumber_reverse` | [Lean file](../../lib/TopComb/GNumbers/LevelSpheres.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsSphereInClass.isLevelSequence_gNumber_two_mul` | [Lean file](../../lib/TopComb/GNumbers/LevelSpheres.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.IsSphereInClass.gNumber_two_mul_symm` | [Lean file](../../lib/TopComb/GNumbers/LevelSpheres.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.finrank_affineStress` | [Lean file](../../lib/TopComb/GNumbers/AffineStresses.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.affineStress_eq_span_pderiv_iff` | [Lean file](../../lib/TopComb/GNumbers/AffineStresses.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.gNumber_joinBoundary` | [Lean file](../../lib/TopComb/GNumbers/JoinBoundaries.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.isSphereInClass_joinBoundary_sub` | [Lean file](../../lib/TopComb/GNumbers/JoinBoundaries.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.exists_sphere_not_isLevel` | [Lean file](../../lib/TopComb/GNumbers/JoinSocles.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.exists_polynomial_not_isLevel` | [Lean file](../../lib/TopComb/GNumbers/JoinSocles.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.exists_algebraicIndependent_real` | [Lean file](../../lib/TopComb/GNumbers/GenericEmbeddings.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.exists_polytope_face_not_participates` | [Lean file](../../lib/TopComb/GNumbers/JoinExamples.lean) | [Audit](../../lib/Audit/GNumbers.lean) |
| `TopComb.GNumbers.not_participates_joinVertex` | [Lean file](../../lib/TopComb/GNumbers/JoinExamples.lean) | [Audit](../../lib/Audit/GNumbers.lean) |

## Differences from the paper

The spheres are homology spheres over any field of characteristic two. The paper uses the field with
two elements. The dimension of a sphere is d in the formal statements and d − 1 in the paper.

In Sections 3 and 6 the paper works over the real numbers, with a generic or natural embedding. The
formal proofs of the lower bounds use the quotient of the face ring by generic linear forms over a
field of rational functions of characteristic two, and linear functionals on its graded parts in
place of affine stresses. The inequalities for the face numbers do not depend on this field.

In Corollaries 6.2, 6.5 and 6.6 the level algebra is an algebra over this field of characteristic
two. The paper has level algebras over the real numbers. The two numbered statements of Corollary
6.5 and the symmetry in Corollary 6.6 do not mention the field.

Corollary 2.4 is derived from Poincaré duality and the weak Lefschetz property: if g_i = 0, the last
nonzero part of the quotient ring is in the socle, and a nonzero element of the socle gives a
missing face. The paper uses the theorem of Murai and Nevo on spheres with g_i = 0.

Proposition 6.1 is cited in the paper from earlier work and proved here by the same argument as
Corollary 2.4.

The star and the link of a face are compared by the elimination of all vertices of the face at the
same time. The paper uses the cone lemma for one vertex and an induction.

Proposition 3.6 has the condition i ≥ 1. In Corollaries 6.2 and 6.5 the number ũ of the paper is
replaced by every s with s ≤ ⌊(d − 1)/2⌋ such that all missing faces have dimension at most d − s; ũ
is the largest such number.

In Theorem 5.1 (1) the dimension of the space of affine 2-stresses of a normal pseudomanifold is
computed from generic rigidity.

In the proof of Theorem 5.1 (2) the stresses on the stars of the faces G_k are ordered such that the
edge from v to w_l is not in the star of G_k for l < k.

In Theorem 5.3 evaluations at zeros of the linear forms replace powers of affine 1-stresses.

The second condition for a reduced sphere is stated as follows: every induced join of the boundaries
of two triangles is the link of a vertex. This is equivalent to the condition in the paper that one
of the two components of the complement has only one vertex.

In the second part of the proof of Lemma 4.5 the formal proof also treats the case that the cycle C
has four vertices and v is a vertex of the triangle in the link of w_i. Then the sphere has only
eight vertices.

In Theorem 5.4 the constant depends only on k and the number of vertices only on k and d, and both
are explicit. The theorem of Björner on face numbers is not used.

In Example 6.8 the last case of the formula is g_j = 2u + 1 − 2j, as in the summary at the end of
the example.

In Corollary 6.9 the spheres are those for k = 1. The formal proof bounds the dimensions of the
parts of the quotient ring over the real numbers directly and does not use the g-theorem. The set of
derivatives in Conjecture 6.7 is replaced by its linear span, which gives a stronger statement.

Theorem 2.5 is quoted in the paper without proof. For d ≥ 5 the formal proof uses Lemma 2.6 for g₂,
the socle of the generic quotient ring and a count of degrees: every vertex whose link has positive
g₂ is joined to all other vertices, there are at least d − 1 such vertices, and the number of
vertices decides between the two joins. The case d = 4 is the classification of spheres of dimension
three above.

In Corollary 6.11 the formal proof shows that the monomial of the face is zero in the quotient ring.
The paper computes a coefficient of an explicit stress.


## Not formalized

- Theorem 2.3, the characterization of the spheres with g_i = 0, which the paper cites.
- The unconditional statements in Corollary 2.10 that γ₂ ≥ 0 for flag spheres of dimension four and
  that 3γ₃ + 4γ₂ ≥ 0 for flag spheres of dimension five. They need the theorem of Davis and Okun on
  flag spheres of dimension three.
- Theorem 3.2 and Corollary 3.4 for real embeddings, and the lift of a stress to the cone with its
  support in Lemma 3.3.
- Theorem 3.7 of Chudnovsky and Nevo under the assumption that all vertex links have g₂ ≥ 1, and
  Remark 3.8 for normal pseudomanifolds that are not flag.
- Proposition 6.1 and Corollary 6.2 for the real numbers with a generic or natural embedding.
- In Theorem 6.3 (3), that one of the summands is a Gorenstein sequence and that the others end in
  zero, and the implications from (2) to (1) and from (1) to (3) in Theorem 6.4.
- The number of vertices and the uniqueness of the sphere K(2, 4) in Section 4, and the cases of
  Conjectures 6.7 and 6.10 that the paper quotes from other work.

## Sources consulted

- arXiv:2604.16905v1 (full text)
