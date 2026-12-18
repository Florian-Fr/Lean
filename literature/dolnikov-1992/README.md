# A generalization of the ham sandwich theorem

V. L. Dol'nikov, *A generalization of the ham sandwich theorem*, Mathematical Notes 52(2), 771–779;
Russian original Matematicheskie Zametki 52(2), 27–37 (1992).

Source: doi:10.1007/BF01236771 — https://doi.org/10.1007/BF01236771

Formalized in this collection; the authors of the paper were not involved.

Generalized charge-partition and transversal results interpolating between ham-sandwich and
centerpoint statements. The hyperplane (k=d) special case of a transversal theorem recalled in the
introduction.

Formalization: TopComb.Transversal; includes Matoušek book result.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Transversal theorem, p. 28 (k=d case) | `TopComb.Transversal.exists_common_transversal_compact` | proved | d families of compact convex sets, each pair within a family intersects, so a common affine hyperplane exists; families may be infinite. Nonempty sets encoded by pair condition allowing identical pair. |
| Transversal theorem, p. 28 (finite-family variant) | `TopComb.Transversal.exists_common_transversal_finite` | proved | For finite families convex sets need not be compact; existence follows by selecting finite points from pairwise intersections. |
| Transversal theorem, p. 28 (k=d case, as Proposition 3.4.2 of Matoušek, Using the Borsuk–Ulam theorem) | `UsingBorsukUlam.proposition_3_4_2` | proved | The book package's statement of the compact form: d intersecting families of compact convex sets in ℝᵈ, d ≥ 1, have a common hyperplane transversal. |
| Transversal theorem, p. 28 (finite families, Theorem 1.2 of arXiv:2210.15423) | `TransversalEquipartitions.theorem_1_2_convex` | proved | The package statement of the finite-family form: if each of d finite families of convex sets in ℝᵈ is intersecting, one affine hyperplane ⟪u, x⟫ = c with u ≠ 0 meets every member of every family. |
| Transversal theorem, p. 28 (polytopes) | `TopComb.Transversal.exists_common_transversal_polytopes` | proved | The form of Theorem 1.2 of arXiv:2210.15423: d finite families of polytopes in ℝᵈ, each given as the convex hull of a finite point set and each family intersecting, have a common hyperplane transversal. |
| Transversal theorem, p. 28 (polytopes, Theorem 1.2 of arXiv:2210.15423) | `TransversalEquipartitions.theorem_1_2` | proved | The package statement of the polytope form, identical to TopComb.Transversal.exists_common_transversal_polytopes. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Transversal.exists_common_transversal_compact` | [Lean file](../../lib/TopComb/Convex/TransversalCompact.lean) | [Audit](../../lib/Audit/MatousekChapters1to4.lean) |
| `TopComb.Transversal.exists_common_transversal_finite` | [Lean file](../../lib/TopComb/Convex/TransversalCompact.lean) | [Audit](../../lib/Audit/MatousekChapters1to4.lean) |
| `UsingBorsukUlam.proposition_3_4_2` | [Lean file](../../books/using-borsuk-ulam/UsingBorsukUlam/Chapter3.lean) | [Audit](../../books/using-borsuk-ulam/AuditChapter3.lean) |
| `TransversalEquipartitions.theorem_1_2_convex` | [Lean file](../../papers/2210.15423/TransversalEquipartitions/Convex.lean) | [Audit](../../papers/2210.15423/Audit.lean) |
| `TopComb.Transversal.exists_common_transversal_polytopes` | [Lean file](../../lib/TopComb/Convex/HyperplaneTransversal.lean) | [Audit](../../lib/Audit/MatousekChapters1to4.lean) |
| `TransversalEquipartitions.theorem_1_2` | [Lean file](../../papers/2210.15423/TransversalEquipartitions/Polytopes.lean) | [Audit](../../papers/2210.15423/Audit.lean) |

## Differences from the paper

The paper's recalled transversal theorem treats k families in R^d (1≤k≤d) whose every d−k+2 members
intersect, yielding a common (k−1)-flat. Lean declarations specialize k=d; only the compact-set
result is a literal paper case. The original text cites Dol'nikov 1981 and 1987 rather than claiming
this theorem as the main Theorem 1 of 1992.

The hyperplane is {x : ⟪u, x⟫ = c} with u ≠ 0 and d ≥ 1. arXiv:2210.15423 (Section 1.1 and Theorem
1.2) attributes the hyperplane-piercing generalization of the ham sandwich theorem to Dol'nikov and
states it for polytopes.


## Not formalized

- Theorem 1 and its charge-theoretic extensions, other k, and the paper's later numbered results are
  not mapped.

## Sources consulted

- https://www.mathnet.ru/eng/mz4677
- https://www.mathnet.ru/php/getFT.phtml?jrnid=mzm&option_lang=eng&paperid=4677&what=fullt (Russian
  original, p. 28 and refs. 10,11)
- https://arxiv.org/abs/2210.15423 (Section 1.1 and Theorem 1.2, restatement for polytopes
  attributed to Dol'nikov; reference list for venue)
- J. Matoušek, Using the Borsuk–Ulam theorem, Proposition 3.4.2 (compact form)
