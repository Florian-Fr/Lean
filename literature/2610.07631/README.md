# A finite-geometric obstruction and a polytopal separation of Buchstaber invariants

Suyoung Choi, Hyeontae Jang, *A finite-geometric obstruction and a polytopal separation of
Buchstaber invariants*, preprint (2026).

Source: arXiv:2610.07631 — https://arxiv.org/abs/2610.07631

Formalized in this collection; the authors of the paper were not involved.

There is a polytopal simplicial sphere that has a characteristic map modulo 2 but none modulo 3, and
so no integral one. Hence its Buchstaber number is smaller than its real Buchstaber number, and not
every characteristic map modulo 2 on a polytopal sphere lifts to an integral one, which answers the
toric lifting problem in the negative. The obstruction is a statement on two families of vectors in
𝔽₃⁴ labelled by the nonzero vectors of 𝔽₂⁴; the sphere is obtained from a cyclic polytope by stellar
subdivisions. Theorem 1.1, the first sentence of Corollary 1.2 in terms of characteristic functions,
Lemmas 2.1 and 2.3 to 2.5, Remark 2.2, Lemma 3.1, Proposition 3.2, the theorem of Ewald and
Shephard, and the statements of Section 1 on the Buchstaber numbers that Theorem 1.1 uses.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.QuasitoricManifolds.exists_isPolytopal_buchstaberNumber_lt` | proved | A polytopal sphere K of dimension n on m vertices, every element of the vertex set a vertex, with a characteristic map modulo 2, none modulo 3 and no integral one, and with s(K) < s_ℝ(K) = m − (n + 1). |
| Theorem 1.1, characteristic maps | `TopComb.QuasitoricManifolds.exists_isPolytopal_isCharacteristic_two_not_three` | proved | The part on characteristic maps modulo 2 and modulo 3. |
| Corollary 1.2, first sentence | `TopComb.QuasitoricManifolds.exists_isSimple_isCharacteristic_two_not_int` | proved | A simple polytope whose facets have a characteristic function over 𝔽₂ and no integral one. |
| Section 1, small covers | `TopComb.QuasitoricManifolds.nonempty_chartedSpace_smallCover_facetComplex` | proved | The small cover of a characteristic function over 𝔽₂ on the facets of a simple d-polytope is a manifold of dimension d. |
| Section 1, quasitoric spaces | `TopComb.QuasitoricManifolds.nonempty_chartedSpace_quasitoricSpace_facetComplex` | proved | The quasitoric space of an integral characteristic function is a manifold of dimension 2d. |
| Section 1, upper bounds | `TopComb.QuasitoricManifolds.buchstaberNumber_le` | proved | s(K) ≤ m − n for a complex with a face of n elements. |
| Section 1, upper bound, real case | `TopComb.QuasitoricManifolds.realBuchstaberNumber_le` | proved | s_ℝ(K) ≤ m − n in the same situation. |
| Section 1, maps modulo 2 | `TopComb.QuasitoricManifolds.realBuchstaberNumber_eq_of_isCharacteristic` | proved | A characteristic map modulo 2 gives s_ℝ(K) = m − n. |
| Section 1, integral maps | `TopComb.QuasitoricManifolds.exists_isCharacteristic_of_buchstaberNumber_eq` | proved | s(K) = m − n gives an integral characteristic map. |
| Section 1, separation | `TopComb.QuasitoricManifolds.buchstaberNumber_lt_realBuchstaberNumber` | proved | A pure complex with a characteristic map modulo 2 and no integral one has s(K) < s_ℝ(K) = m − n. |
| Lemma 2.1 | `TopComb.QuasitoricManifolds.not_exists_mixed_families` | proved | There are no two families of vectors of 𝔽₃⁴, indexed by the nonzero vectors of 𝔽₂⁴, with det(u_a, u_b, v_c, v_d) ≠ 0 for every basis (a, b, c, d). |
| Remark 2.2 | `TopComb.QuasitoricManifolds.not_isCharacteristic_universalComplex` | proved | The real universal complex of 𝔽₂⁴ has no characteristic map modulo 3. |
| Lemma 2.3 | `TopComb.QuasitoricManifolds.not_exists_det_ne_zero_of_alternatingBases` | proved | No 4 × m matrix over 𝔽₃ has nonzero minors on all sets of the family 𝒪, for every number m ≥ 30(3·41³⁰ + 1) of columns. |
| Lemma 2.3, the family is nonempty | `TopComb.QuasitoricManifolds.alternatingBases_nonempty` | proved | The family 𝒪 is nonempty. |
| Lemma 2.4 | `TopComb.Matrix.IsKernelBasis.det_ne_zero_iff` | proved | Complementary minors of a matrix and of a basis of its kernel vanish together. |
| Lemma 2.5 | `TopComb.QuasitoricManifolds.exists_relative_subdivision` | proved | A labelling by nonzero vectors of 𝔽₂^d extends to a characteristic map modulo 2 after stellar subdivisions that keep the facets with independent labels and polytopality. Also: the vertices remain vertices. |
| Theorem of Ewald and Shephard (cited) | `TopComb.IsPolytopal.stellarSubdivision` | proved | Stellar subdivisions of polytopal spheres are polytopal. |
| Lemma 3.1 | `TopComb.Polytope.compl_mem_cyclicBoundary_of_alternating` | proved | The complement of a set of alternating parity is a facet of the cyclic polytope, for sets of any size. |
| Proposition 3.2 | `TopComb.QuasitoricManifolds.exists_isPolytopal_compl_alternatingBases_mem` | proved | A polytopal sphere with a characteristic map modulo 2 that contains the complements of the sets of 𝒪 as facets with their labels. |
| Definitions, pure complexes | `TopComb.QuasitoricManifolds.isCharacteristic_iff_isBasis` | proved | For pure complexes the condition on all faces is the printed condition on the facets. |
| Definitions, simple polytopes | `TopComb.QuasitoricManifolds.isCharacteristic_facetComplex_iff` | proved | Characteristic functions on the facets of a simple polytope: bases at every vertex. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.QuasitoricManifolds.exists_isPolytopal_buchstaberNumber_lt` | [Lean file](../../lib/TopComb/QuasitoricManifolds/Lifting/BuchstaberSeparation.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.QuasitoricManifolds.exists_isPolytopal_isCharacteristic_two_not_three` | [Lean file](../../lib/TopComb/QuasitoricManifolds/Lifting/SeparatingSphere.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.QuasitoricManifolds.exists_isSimple_isCharacteristic_two_not_int` | [Lean file](../../lib/TopComb/QuasitoricManifolds/Lifting/BuchstaberSeparation.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.QuasitoricManifolds.nonempty_chartedSpace_smallCover_facetComplex` | [Lean file](../../lib/TopComb/QuasitoricManifolds/SimplePolytopes.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.QuasitoricManifolds.nonempty_chartedSpace_quasitoricSpace_facetComplex` | [Lean file](../../lib/TopComb/QuasitoricManifolds/SimplePolytopes.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.QuasitoricManifolds.buchstaberNumber_le` | [Lean file](../../lib/TopComb/QuasitoricManifolds/BuchstaberNumbers.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.QuasitoricManifolds.realBuchstaberNumber_le` | [Lean file](../../lib/TopComb/QuasitoricManifolds/BuchstaberNumbers.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.QuasitoricManifolds.realBuchstaberNumber_eq_of_isCharacteristic` | [Lean file](../../lib/TopComb/QuasitoricManifolds/BuchstaberNumbers.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.QuasitoricManifolds.exists_isCharacteristic_of_buchstaberNumber_eq` | [Lean file](../../lib/TopComb/QuasitoricManifolds/BuchstaberNumbers.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.QuasitoricManifolds.buchstaberNumber_lt_realBuchstaberNumber` | [Lean file](../../lib/TopComb/QuasitoricManifolds/BuchstaberNumbers.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.QuasitoricManifolds.not_exists_mixed_families` | [Lean file](../../lib/TopComb/QuasitoricManifolds/Lifting/MixedBases.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.QuasitoricManifolds.not_isCharacteristic_universalComplex` | [Lean file](../../lib/TopComb/QuasitoricManifolds/Lifting/RepeatedColumns.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.QuasitoricManifolds.not_exists_det_ne_zero_of_alternatingBases` | [Lean file](../../lib/TopComb/QuasitoricManifolds/Lifting/RepeatedColumns.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.QuasitoricManifolds.alternatingBases_nonempty` | [Lean file](../../lib/TopComb/QuasitoricManifolds/Lifting/RepeatedColumns.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.Matrix.IsKernelBasis.det_ne_zero_iff` | [Lean file](../../lib/TopComb/LinAlg/ComplementaryMinors.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.QuasitoricManifolds.exists_relative_subdivision` | [Lean file](../../lib/TopComb/QuasitoricManifolds/Lifting/RelativeSubdivision.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.IsPolytopal.stellarSubdivision` | [Lean file](../../lib/TopComb/BierSymmetry/StellarSubdivisions.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.Polytope.compl_mem_cyclicBoundary_of_alternating` | [Lean file](../../lib/TopComb/Polytope/CyclicBoundary.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.QuasitoricManifolds.exists_isPolytopal_compl_alternatingBases_mem` | [Lean file](../../lib/TopComb/QuasitoricManifolds/Lifting/SeparatingSphere.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.QuasitoricManifolds.isCharacteristic_iff_isBasis` | [Lean file](../../lib/TopComb/QuasitoricManifolds/Lifting/FacetDeterminants.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |
| `TopComb.QuasitoricManifolds.isCharacteristic_facetComplex_iff` | [Lean file](../../lib/TopComb/QuasitoricManifolds/SimplePolytopes.lean) | [Audit](../../lib/Audit/BuchstaberSeparation.lean) |

## Differences from the paper

Subtori in the Buchstaber number: a subtorus of dimension r of T^m is encoded as the image of ℝ^r
under t ↦ exp(2πiMt) for an integer matrix M whose r columns form a basis of a saturated sublattice
of ℤ^m. Every such image is a subtorus, and the formal number agrees with the printed s(K) by the
classical fact that every subtorus has this form; that fact is not proved here.

Corollary 1.2 is stated as: a simple polytope has a characteristic function over 𝔽₂ on its facets
and no integral one. The wording with small covers and quasitoric manifolds rests on the
correspondence of Davis and Januszkiewicz, which the paper cites and which is not proved here.
Proved are that the small cover and the quasitoric space of such characteristic functions are
manifolds of dimension d and 2d.

The rank r of a subgroup of ℤ₂^m is expressed by 2^r elements. The dimension of K is n in Lean and n
− 1 in the paper, and the vectors have n + 1 coordinates. Columns are numbered from 0, and the
listing of the 15 labels is a parameter.

Proofs that differ: in Lemma 2.1 the step at the Fano plane is a computation, not a citation of
Oxley; Lemma 2.5 is proved by an induction on the sum of (d + 1)^|det V_G| over the facets, in place
of the largest even determinant and its multiplicity. The theorem of Ewald and Shephard, cited in
the paper, is proved.


## Not formalized

- The second sentence of Corollary 1.2, on fixed sets of the conjugation and weak equivariant
  homeomorphisms.
- The correspondence of Davis and Januszkiewicz.
- Statements of Section 1 that the paper cites and Theorem 1.1 does not need: s(K) ≤ s_ℝ(K) in
  general, and the converse directions: an integral characteristic map gives s(K) = m − n, and
  s_ℝ(K) = m − n gives a characteristic map modulo 2.

## Sources consulted

- arXiv:2610.07631v1 (full text)
