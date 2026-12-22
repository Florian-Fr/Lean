# Vietoris thickenings and complexes are weakly homotopy equivalent

Patrick Gillespie, *Vietoris thickenings and complexes are weakly homotopy equivalent*, Journal of
Applied and Computational Topology 8(1), 35–53 (2024).

Source: arXiv:2303.01019 — https://arxiv.org/abs/2303.01019

Formalized in this collection; the authors of the paper were not involved.

For a uniformly bounded open cover of a metric space, the natural bijection from the Vietoris
complex to the Vietoris metric thickening is a weak homotopy equivalence; consequences for homology
and persistence. Theorem 1, Corollary 2, and Corollary 3 on positive scales.

Formalization: Paper package 1706.04876 (MetricReconstruction), with the general open-cover theorem
of that package.

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `MetricReconstruction.open_cover_toThickening_weak` | proved | For open sets U i covering a metric space (encoded by the face condition of the Vietoris complex) with diameters bounded by a common D ≥ 0, the natural map from the realization to the thickening is bijective and a weak homotopy equivalence. |
| Corollary 2 | `MetricReconstruction.vietoris_homology_cohomology_iso` | proved | The same map induces isomorphisms in singular homology and cohomology, for arbitrary coefficient modules (the paper leaves the coefficients unspecified). |
| Corollary 3 (Vietoris–Rips, positive scales) | `MetricReconstruction.openRipsRealizationPersistentHomologyIso_hom_app` | proved-weaker | The natural isomorphism of persistence modules of the strict Rips complex and thickening has the components induced by the natural map, indexed by r > 0, for any ring of coefficients. |
| Corollary 3 (Čech, positive scales) | `MetricReconstruction.openCechRealizationPersistentHomologyIso_hom_app` | proved-weaker | The same for the Čech complex and thickening, indexed by r > 0. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `MetricReconstruction.open_cover_toThickening_weak` | [Lean file](../../papers/1706.04876/MetricReconstruction/OpenVietoris.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.vietoris_homology_cohomology_iso` | [Lean file](../../papers/1706.04876/MetricReconstruction/OpenVietoris.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.openRipsRealizationPersistentHomologyIso_hom_app` | [Lean file](../../papers/1706.04876/MetricReconstruction/OpenVietoris.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.openCechRealizationPersistentHomologyIso_hom_app` | [Lean file](../../papers/1706.04876/MetricReconstruction/OpenVietoris.lean) | [Audit](../../papers/1706.04876/Audit.lean) |

## Differences from the paper

Corollary 3 is indexed by r > 0 only. The paper indexes by all of (ℝ, ≤), with both sides empty for
r ≤ 0; a simplicial complex in the library contains all singletons, so the empty complex at r ≤ 0 is
not expressed.

Uniformly bounded is read as a common bound D ≥ 0 on distances within each member; the index type is
arbitrary, repetitions and empty members are allowed.

The homology and cohomology statements allow arbitrary coefficients, the persistence statements any
ring; the paper uses field coefficients for Corollary 3.


## Not formalized

- Persistence at scales r ≤ 0 (both sides empty) is not stated.

## Sources consulted

- https://arxiv.org/abs/2303.01019v2 (TeX and PDF of v2, 12 September 2023: Theorem 1, p. 2;
  Corollaries 2 and 3, p. 3; read on 2026-12-21)
- Bibliography of arXiv:2512.23108 (journal reference)
