# A smooth, complex generalization of the Hobby-Rice theorem

O. Lazarev, E. H. Lieb, *A smooth, complex generalization of the Hobby-Rice theorem*, Indiana
University Mathematics Journal 62(4), 1133–1141 (2013).

Source: arXiv:1205.5059 — https://arxiv.org/abs/1205.5059

Formalized in this collection; the authors of the paper were not involved.

A smooth unit complex multiplier annihilating a finite integrable family, with applications to
smooth orthogonalization. Unit-interval annihilation (weaker endpoint requirements than Theorem
1.1), including a quantitative bound from the collection's paper.

Formalization: papers/1906.04417; library TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 (weaker conclusion) | `NonlinearLL.lazarev_lieb_unbounded` | proved-weaker | Paper gives g∈C_c^∞(0,1;ℝ) with ∫fⱼe^{ig}=0. Lean gives a unit-circle-valued smooth h on [0,1] for complex interval-integrable data; SmoothCircleMap in Spaces.lean requires ContDiffOn and unit norm, not h=1 near the endpoints. |
| Theorem 1.1 (quantitative variant, weaker endpoint condition) | `NonlinearLL.lazarev_lieb` | proved-weaker | Also bounds the library's W¹,¹ quantity by 1+2πn; this bound is not asserted in the 2013 paper, and does not impose compact support on a phase. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `NonlinearLL.lazarev_lieb_unbounded` | [Lean file](../../papers/1906.04417/NonlinearLL/Main.lean) | [Audit](../../papers/1906.04417/Audit.lean) |
| `NonlinearLL.lazarev_lieb` | [Lean file](../../papers/1906.04417/NonlinearLL/Main.lean) | [Audit](../../papers/1906.04417/Audit.lean) |

## Differences from the paper

Printed compactly supported real phase, hence multiplier equal to 1 in neighborhoods of both
endpoints, is stronger than the Lean smooth-circle-map conclusion. The Lean theorem works directly
for complex data, which the paper notes by taking real and imaginary parts.

The bound ‖h‖_{W^{1,1}} ≤ 1 + 2πn added by NonlinearLL.lazarev_lieb is Corollary 1.4 of
arXiv:1906.04417 (F. Frick, M. Superdock), where the theorem is stated in the form of that paper's
Theorem 1.2; it is not part of the 2013 paper.

The Lean h is C^∞ on the closed interval [0, 1] (ContDiffOn) with |h| = 1 there; it can be written
e^{ig} with g smooth on [0, 1], but g is not asserted to have compact support in (0, 1).


## Not formalized

- Compactly supported phase conclusion, Corollary 1.2 on ℝᴺ and Corollary 1.3 on smooth
  orthogonalization in L²(ℝᴺ), separate Theorem 2.1 and auxiliary results are not mapped.
- Theorem 2.1 is the special case used in the paper's own proof; it has no separate Lean statement.

## Sources consulted

- https://arxiv.org/pdf/1205.5059 (Theorem 1.1, Corollaries 1.2–1.3)
- https://doi.org/10.1512/iumj.2013.62.5062
- https://collaborate.princeton.edu/en/publications/a-smooth-complex-generalization-of-the-hobby-rice-theorem/
- https://arxiv.org/abs/1205.5059v3 (statements and numbering followed: Theorem 1.1, remark on
  complex data, Corollaries 1.2–1.3, Theorem 2.1)
- arXiv:1906.04417 reference list (issue number of the journal version)
