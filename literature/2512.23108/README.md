# Vietoris thickenings and complexes of manifolds are homotopy equivalent

Henry Adams, Alexandre Karassev, Žiga Virk, *Vietoris thickenings and complexes of manifolds are
homotopy equivalent*, arXiv preprint (v1, 28 December 2025).

Source: arXiv:2512.23108 — https://arxiv.org/abs/2512.23108

Formalized in this collection; the authors of the paper were not involved.

For a uniformly bounded open cover of a finite-dimensional Polish metric space the natural map from
the Vietoris complex to the Vietoris thickening is a homotopy equivalence; consequences for Rips and
ambient Čech complexes and a metric form of Latschev's theorem. Theorem 3.1 and Corollaries 3.2 and
3.5, in the printed (finite-dimensional Polish) case.

Formalization: Paper package 1706.04876 (MetricReconstruction); the general (non-Polish) forms are
results of that package, and only the printed case is credited to this paper.

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.1 | `MetricReconstruction.open_cover_toThickening` | proved | For a uniformly bounded open cover, the natural map from the realization of the Vietoris complex to the thickening is the forward map of a homotopy equivalence. No finite-dimensionality or Polish hypothesis is needed in Lean. |
| Corollary 3.2 (Vietoris–Rips) | `MetricReconstruction.toThickening_openRips_homotopyEquiv` | proved | For r > 0 the natural map from the strict Rips complex to the strict Rips thickening is a homotopy equivalence, for every metric space. |
| Corollary 3.2 (ambient Čech) | `MetricReconstruction.ambient_cech_toThickening` | proved | For an isometric embedding X → Z (Z ⊇ X extending the metric) and r > 0, the same for the ambient Čech complex, whose faces are the σ with a common point z ∈ Z of the open r-balls; centers outside X are allowed. |
| Corollary 3.5 | `MetricReconstruction.rips_metric_reconstruction_Ioc` | proved | For a closed Riemannian manifold M: ∃ r₀ > 0 ∀ r ∈ (0, r₀] ∃ δ > 0 such that every metric space Y with GH distance < δ to M has strict Rips thickening at scale r homotopy equivalent to M; Y need not be finite-dimensional or Polish. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `MetricReconstruction.open_cover_toThickening` | [Lean file](../../papers/1706.04876/MetricReconstruction/OpenVietoris.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.toThickening_openRips_homotopyEquiv` | [Lean file](../../papers/1706.04876/MetricReconstruction/OpenGeneralHomotopyEquivalence.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.ambient_cech_toThickening` | [Lean file](../../papers/1706.04876/MetricReconstruction/OpenVietoris.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.rips_metric_reconstruction_Ioc` | [Lean file](../../papers/1706.04876/MetricReconstruction/OpenReconstruction.lean) | [Audit](../../papers/1706.04876/Audit.lean) |

## Differences from the paper

The Lean statements of Theorem 3.1 and Corollary 3.5 drop the hypothesis “finite-dimensional
Polish”. This generality comes from the earlier theorem
toThickening_homotopyEquiv_of_open_face_enlargements of the package 1706.04876; the paper describes
the general case as unknown. Only the printed specialization is credited to the paper.

Gromov–Hausdorff distance is the correspondence form, and the Riemannian manifold is compact and
boundaryless; connectedness of a nonempty manifold follows from the metric instance.

Corollary 3.2 uses an isometric embedding i : X → Z in place of a superset Z ⊇ X;
MetricReconstruction.ambientCechLtComplex_id identifies the intrinsic case.


## Not formalized

- Corollary 3.6 (0-homotopy interleaving) and the strong local contractibility results of §4 are not
  formalized.

## Sources consulted

- https://arxiv.org/abs/2512.23108v1 (TeX and PDF: Theorem 3.1 and Corollary 3.2, p. 5; Corollary
  3.5; read on 2026-12-21)
