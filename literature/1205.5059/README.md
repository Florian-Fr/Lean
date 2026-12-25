# A smooth, complex generalization of the Hobby-Rice theorem

O. Lazarev, E. H. Lieb, *A smooth, complex generalization of the Hobby-Rice theorem*, Indiana
University Mathematics Journal 62(4), 1133–1141 (2013).

Source: arXiv:1205.5059 — https://arxiv.org/abs/1205.5059

Formalized in this collection; the authors of the paper were not involved.

A smooth, compactly supported real phase g with ∫ fⱼ e^{ig} = 0 for finitely many integrable
functions, with applications to smooth orthogonalization. Theorem 1.1 and Corollaries 1.2 and 1.3.

Formalization: papers/1906.04417; library TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.lazarev_lieb_compact_support` | proved | For integrable complex functions f₁,…,fₙ on (0,1) there is a smooth real function g with compact support in (0,1) such that every fⱼ e^{ig} has integral zero. |
| Corollary 1.2 | `TopComb.exists_smooth_phase_euclidean` | proved | The same on ℝᴺ, N ≥ 1, with a smooth real function g. |
| Corollary 1.3 | `TopComb.exists_smooth_phases_orthogonal_euclidean` | proved | For functions in L²(ℝᴺ) there are smooth real functions gⱼ such that the functions fⱼ e^{i gⱼ} are pairwise orthogonal. |
| Corollary 1.3 (general form) | `TopComb.exists_smooth_phases_orthogonal` | proved | The version for functions in L² of a measure space with a real function q whose level sets have measure zero; the phases are smooth functions of q. |
| Theorem 1.1 (general form) | `TopComb.exists_smooth_phase` | proved | The version for integrable functions on a measure space with a real function q whose level sets have measure zero; the phase is a smooth compactly supported function of q. |
| Theorem 1.1 (weaker conclusion) | `NonlinearLL.lazarev_lieb_unbounded` | proved-weaker | Paper gives g∈C_c^∞(0,1;ℝ) with ∫fⱼe^{ig}=0. Lean gives a unit-circle-valued smooth h on [0,1] for complex interval-integrable data; SmoothCircleMap in Spaces.lean requires ContDiffOn and unit norm, not h=1 near the endpoints. |
| Theorem 1.1 (quantitative variant, weaker endpoint condition) | `NonlinearLL.lazarev_lieb` | proved-weaker | Also bounds the library's W¹,¹ quantity by 1+2πn; this bound is not asserted in the 2013 paper, and does not impose compact support on a phase. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.lazarev_lieb_compact_support` | [Lean file](../../lib/TopComb/HobbyRice/SmoothPhase.lean) | [Audit](../../lib/Audit/HobbyRiceSmoothPhase.lean) |
| `TopComb.exists_smooth_phase_euclidean` | [Lean file](../../lib/TopComb/HobbyRice/SmoothPhase.lean) | [Audit](../../lib/Audit/HobbyRiceSmoothPhase.lean) |
| `TopComb.exists_smooth_phases_orthogonal_euclidean` | [Lean file](../../lib/TopComb/HobbyRice/SmoothPhase.lean) | [Audit](../../lib/Audit/HobbyRiceSmoothPhase.lean) |
| `TopComb.exists_smooth_phases_orthogonal` | [Lean file](../../lib/TopComb/HobbyRice/SmoothPhase.lean) | [Audit](../../lib/Audit/HobbyRiceSmoothPhase.lean) |
| `TopComb.exists_smooth_phase` | [Lean file](../../lib/TopComb/HobbyRice/SmoothPhase.lean) | [Audit](../../lib/Audit/HobbyRiceSmoothPhase.lean) |
| `NonlinearLL.lazarev_lieb_unbounded` | [Lean file](../../papers/1906.04417/NonlinearLL/Main.lean) | [Audit](../../papers/1906.04417/Audit.lean) |
| `NonlinearLL.lazarev_lieb` | [Lean file](../../papers/1906.04417/NonlinearLL/Main.lean) | [Audit](../../papers/1906.04417/Audit.lean) |

## Differences from the paper

The Lean theorems work directly for complex data, which the paper notes by taking real and imaginary
parts.

The proof differs from the paper: it does not pass through Theorem 2.1, which is the special case
used in the paper's own proof and has no separate Lean statement.

Corollaries 1.2 and 1.3 are stated on ℝᴺ with N ≥ 1, as the paper implicitly does; the dimension is
written N + 1 in Lean.

The bound ‖h‖_{W^{1,1}} ≤ 1 + 2πn added by NonlinearLL.lazarev_lieb is Corollary 1.4 of
arXiv:1906.04417 (F. Frick, M. Superdock), where the theorem is stated in the form of that paper's
Theorem 1.2; it is not part of the 2013 paper.


## Not formalized

- Theorem 2.1 is a special case and has no separate Lean statement.

## Sources consulted

- https://arxiv.org/pdf/1205.5059 (Theorem 1.1, Corollaries 1.2–1.3)
- https://doi.org/10.1512/iumj.2013.62.5062
- https://collaborate.princeton.edu/en/publications/a-smooth-complex-generalization-of-the-hobby-rice-theorem/
- https://arxiv.org/abs/1205.5059v3 (statements and numbering followed: Theorem 1.1, remark on
  complex data, Corollaries 1.2–1.3, Theorem 2.1)
- arXiv:1906.04417 reference list (issue number of the journal version)
