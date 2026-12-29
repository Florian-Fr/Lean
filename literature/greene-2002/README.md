# A new short proof of Kneser's conjecture

Joshua E. Greene, *A new short proof of Kneser's conjecture*, American Mathematical Monthly 109(10),
918–920 (2002).

Formalized in this collection; the authors of the paper were not involved.

A short proof of Kneser’s conjecture from a form of the Borsuk–Ulam theorem in which every set of a
cover of the sphere is open or closed. The points on the sphere only have to be in general position.
The lemma on covers of the sphere by open or closed sets, and the theorem on partitions of the
n-element subsets of a set with 2n + k elements, both with the proofs of the paper.

Formalization: TopComb library and catalogue; paper packages 1607.01003 (IntersectionPatterns) and
2106.14677 (ProjectiveCodes) for the other proofs; the coloring with k + 2 colors is vendored
PaperLib code.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem (Kneser’s conjecture), with the proof of the paper | `TopComb.exists_disjoint_eq_of_generalPosition` | proved | If the n-element subsets of a set with 2n + k elements are divided into k + 1 classes, one of the classes has two disjoint members. The proof takes 2n + k points in general position on the sphere S^{k+1} and applies the lemma to the k + 1 open sets of the centers of the hemispheres that contain a member of a class, and the closed complement of their union. |
| Lemma, with the proof of the paper | `TopComb.BorsukUlam.exists_antipodal_mem_of_open_or_closed` | proved | If m + 1 sets, each of them open or closed, cover the sphere S^m, one of the sets contains a pair of antipodal points. The proof is by induction on the number of closed sets. |
| Theorem, as a chromatic number, with the proof of the paper for the lower bound | `TopComb.chromaticNumber_kneserGraph_of_generalPosition` | proved | For n ≥ 1 the Kneser graph of the n-element subsets of a set with 2n + k elements has chromatic number k + 2. |
| Proof of the lemma, case of open sets | `TopComb.BorsukUlam.exists_antipodal_mem_of_open_cover_lebesgue` | proved | If m + 1 open sets cover S^m, one of them contains a pair of antipodal points. With a Lebesgue number of the cover the open sets are replaced by finite unions of closed balls. |
| Proof of the theorem, points in general position | `TopComb.exists_generalPosition_sphere` | proved | For all d and N there are N points on S^d such that every great sphere {x \| ⟨a, x⟩ = 0} contains at most d of them. |
| Theorem, by the topological Radon theorem | `IntersectionPatterns.theorem_3_2` | proved | Every coloring of the n-subsets of a (2n + k)-set with k + 1 colors has two disjoint sets of the same color. |
| Lemma, by another proof | `ProjectiveCodes.theorem_14` | proved | If d + 1 sets cover the d-sphere and the first d of them are each open or closed, one of the sets contains a pair of antipodal points. The paper assumes that all d + 1 sets are open or closed. |
| Theorem, as a chromatic number, by another proof | `TopBounds.BoxComplex.chromaticNumber_kneser` | proved | χ(KG(n, k)) = n − 2k + 2 for k ≥ 1 and n ≥ 2k. |
| Theorem, lower bound, by the neighborhood complex | `TopComb.NeighborhoodComplex.chromaticNumber_kneser_ge` | proved | χ(KG(n, k)) ≥ n − 2k + 2 for k ≥ 1 and n ≥ 2k, through the connectivity of the neighborhood complex. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_disjoint_eq_of_generalPosition` | [Lean file](../../lib/TopComb/Kneser/GeneralPositionCover.lean) | [Audit](../../lib/Audit/GeneralPositionCover.lean) |
| `TopComb.BorsukUlam.exists_antipodal_mem_of_open_or_closed` | [Lean file](../../lib/TopComb/BorsukUlamOpenClosedCovers.lean) | [Audit](../../lib/Audit/GeneralPositionCover.lean) |
| `TopComb.chromaticNumber_kneserGraph_of_generalPosition` | [Lean file](../../lib/TopComb/Kneser/GeneralPositionCover.lean) | [Audit](../../lib/Audit/GeneralPositionCover.lean) |
| `TopComb.BorsukUlam.exists_antipodal_mem_of_open_cover_lebesgue` | [Lean file](../../lib/TopComb/BorsukUlamOpenClosedCovers.lean) | [Audit](../../lib/Audit/GeneralPositionCover.lean) |
| `TopComb.exists_generalPosition_sphere` | [Lean file](../../lib/TopComb/Kneser/GeneralPositionCover.lean) | [Audit](../../lib/Audit/GeneralPositionCover.lean) |
| `IntersectionPatterns.theorem_3_2` | [Lean file](../../papers/1607.01003/IntersectionPatterns/Kneser.lean) | [Audit](../../papers/1607.01003/Audit.lean) |
| `ProjectiveCodes.theorem_14` | [Lean file](../../papers/2106.14677/ProjectiveCodes/Classical.lean) | [Audit](../../papers/2106.14677/Audit.lean) |
| `TopBounds.BoxComplex.chromaticNumber_kneser` | [Lean file](../../catalogue/TopBounds/BoxComplex.lean) | [Audit](../../catalogue/Audit.lean) |
| `TopComb.NeighborhoodComplex.chromaticNumber_kneser_ge` | [Lean file](../../lib/TopComb/Nerve/NeighborhoodComplex.lean) | [Audit](../../lib/Audit/Nerve.lean) |

## Differences from the paper

The first five results follow the paper. The paper takes any points in general position on S^{k+1};
Lean takes the normalized points (1, t, …, t^{k+1}) of the moment curve for t = 0, 1, 2, …, for
which general position follows from the number of zeros of a polynomial.

The theorem of Lyusternik, Shnirelman and Borsuk for closed sets, which the paper quotes, is proved
in the library from the Borsuk–Ulam theorem.

The upper bound k + 2 for the chromatic number comes from the coloring of the vendored PaperLib
code, which is the partition of Kneser that the introduction of the paper recalls.

The library has further proofs. The theorem also follows from the topological Radon theorem, as in
arXiv:1607.01003, and from the connectivity of the neighborhood complex, as in the proof of Lovász.
The exact value in the catalogue is taken from vendored PaperLib code (Schrijver’s theorem and the
coloring). For the second proof of the lemma nothing is assumed about the last set of the cover.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- Amer. Math. Monthly 109, no. 10 (December 2002), 918–920 (the printed paper; read in full)
