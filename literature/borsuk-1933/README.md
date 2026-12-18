# Drei Sätze über die n-dimensionale euklidische Sphäre

Karol Borsuk, *Drei Sätze über die n-dimensionale euklidische Sphäre*, Fundamenta Mathematicae 20,
177–190 (1933).

Source: doi:10.4064/fm-20-1-177-190 — https://doi.org/10.4064/fm-20-1-177-190

Formalized in this collection; the authors of the paper were not involved.

Three fundamental antipodal properties of spheres: essentiality of odd sphere maps, coincidences
under maps to Euclidean space, and a covering obstruction. All three statements in standard forms:
odd degree, antipodal coincidence (also lower-dimensional targets), and closed-cover conclusion.

Formalization: TopComb: Satz II uses vendored PaperLib.OctahedralTucker through a wrapper; Satz I
derives sphere degree from vendored Brouwer degree; Satz III is an independent formal derivation
from Satz II, so not entirely vendored..

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Satz I | `TopComb.BorsukDegree.odd_sphereDegree_of_odd` | proved | An odd self-map of the unit sphere of any nontrivial finite-dimensional normed real space has odd degree, implying its essentiality. |
| Satz II | `TopComb.BorsukUlam.exists_antipodal_eq_euclidean` | proved | Identifies antipodal pair for continuous map S^n→R^k with k≤n; includes printed k=n. |
| Satz II (odd form) | `TopComb.BorsukUlam.exists_zero_of_odd_euclidean` | proved | Equivalent form: a continuous odd map Sⁿ → ℝᵏ with k ≤ n has a zero. |
| Satz II (spherical form) | `TopComb.BorsukUlam.no_odd_map` | proved | Equivalent form: for k < n there is no continuous odd map Sⁿ → Sᵏ. |
| Satz III | `TopComb.BorsukUlam.exists_antipodal_mem_of_closed_cover` | proved | n+1 relatively closed cover members in S^n, hence compact, one contains both x and −x; contrapositive of printed statement. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.BorsukDegree.odd_sphereDegree_of_odd` | [Lean file](../../lib/TopComb/Index/BorsukDegree.lean) | [Audit](../../lib/Audit/BorsukDegree.lean) |
| `TopComb.BorsukUlam.exists_antipodal_eq_euclidean` | [Lean file](../../lib/TopComb/BorsukUlam.lean) | [Audit](../../lib/Audit/BorsukUlam.lean) |
| `TopComb.BorsukUlam.exists_zero_of_odd_euclidean` | [Lean file](../../lib/TopComb/BorsukUlam.lean) | [Audit](../../lib/Audit/BorsukUlam.lean) |
| `TopComb.BorsukUlam.no_odd_map` | [Lean file](../../lib/TopComb/BorsukUlam.lean) | [Audit](../../lib/Audit/BorsukUlam.lean) |
| `TopComb.BorsukUlam.exists_antipodal_mem_of_closed_cover` | [Lean file](../../lib/TopComb/BorsukUlamLyusternikShnirelman.lean) | [Audit](../../lib/Audit/MatousekChapters1to4.lean) |

## Differences from the paper

Satz I uses degree (a stronger form of essentiality); Satz II permits k≤n. Satz III uses subsets of
S^n and is phrased contrapositively.

Satz I is stated for a continuous self-map g of the unit sphere of a finite-dimensional real normed
space E ≠ 0 with g(−x) = −g(x), which has odd degree (ContinuousMap.sphereDegree). Since the degree
is a homotopy invariant and a constant map has degree 0, such a map is not homotopic to a constant,
which is Borsuk's "wesentlich"; this last step is not stated as a separate declaration.

In Satz III Borsuk's sets are compact ("in sich kompakt") subsets of Sⁿ, which are exactly the
closed ones.


## Not formalized

- The auxiliary statements of the paper's proof (on the function space S_n^M and its components) are
  not formalized as such.

## Sources consulted

- https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/20/0/93008/drei-satze-uber-die-n-dimensionale-euklidische-sphare
  (bibliography)
- J. Matoušek, Using the Borsuk–Ulam Theorem (2003), §§2.1 and 2.3 (standard secondary source)
- https://repositorio.ufscar.br/server/api/core/bitstreams/4f1d3b8b-0c9c-4ded-91b0-5339fe8028a2/content#page=6
  (epigraph transcribes three German statement labels)
- Fundamenta Mathematicae archive scan (IMPAN), Fund. Math. 20 (1933), 177–190 (Sätze I–III;
  statements and bibliographic data checked)
- J. Matoušek, Using the Borsuk–Ulam Theorem, Theorem 2.1.1 (derivation of Satz III from Satz II)
