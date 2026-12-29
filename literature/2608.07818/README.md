# Counterexamples to the weak Hedetniemi Conjecture

Steven Raanes, *Counterexamples to the weak Hedetniemi Conjecture*, preprint (2026).

Source: arXiv:2608.07818 — https://arxiv.org/abs/2608.07818

Formalized in this collection; the authors of the paper were not involved.

For every n there are finite graphs G and H of chromatic number more than n whose categorical
product has a proper coloring with five colors. So the Poljak–Rödl function, the least chromatic
number of a product of two graphs of chromatic number at least n, is bounded, and the weak form of
Hedetniemi’s conjecture does not hold. The construction and the proof are due to Raanes. The bound
stated in version 1 is 4. It uses a map to the 2-sphere that is not available; with the 3-sphere in
its place the same proof gives 5. Julius A. Zeiss pointed this out in arXiv:2610.41977 (Section 3.1)
and reports that a correction of the argument gives five colors. Theorems 1.1 and 3.7 with the bound
5 in place of 4, with Lemmas 2.6, 3.2 and 3.4–3.6 and Remark 3.8, on which the proof rests.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1, with the bound 5 | `TopComb.WeakHedetniemi.poljakRodl_le_five` | proved | The Poljak–Rödl function is at most 5. The paper states the bound 4. |
| Theorem 1.1, weak conjecture | `TopComb.WeakHedetniemi.not_tendsto_poljakRodl` | proved | The Poljak–Rödl function does not tend to infinity. |
| Theorem 3.7 and Remark 3.8, with the bound 5 | `TopComb.WeakHedetniemi.exists_tensor_colorable_five` | proved | For every n there are finite graphs G and H of chromatic number more than n such that the product of G and H has a proper coloring with 5 colors. The paper states the bound 4. |
| Introduction, Poljak–Rödl function | `TopComb.WeakHedetniemi.poljakRodl_mem` | proved | The minimum in the definition of the Poljak–Rödl function is attained. |
| Introduction, monotonicity | `TopComb.WeakHedetniemi.poljakRodl_mono` | proved | The Poljak–Rödl function is monotone. |
| Introduction, upper bound n | `TopComb.WeakHedetniemi.poljakRodl_le_self` | proved | The value of the Poljak–Rödl function at n is at most n. |
| Lemma 2.6, for the 3-sphere | `TopComb.WeakHedetniemi.exists_map_commuting_twist` | proved | Let p be odd, and let g be the product of −1 on a plane and the rotation by (p − 1)π/p on the orthogonal plane of ℝ⁴. A compact Hausdorff space with a free action of the cyclic group of order 2p has an equivariant map to the unit sphere S³, on which the generator acts by g. In the paper −1 acts on a line, and the target is S². |
| Lemma 2.6, null-homotopic self-map | `TopComb.WeakHedetniemi.exists_nullhomotopic_commuting_twist` | proved | The sphere S³ has a null-homotopic self-map that commutes with g. The equivariant maps to S³ are built from it. |
| Lemma 3.2 | `TopComb.WeakHedetniemi.generalizedBorsukGraph.exists_hom_of_uniformContinuous` | proved | A uniformly continuous equivariant map induces homomorphisms of generalized Borsuk graphs. The self-map of the target moves every point by at least ε, since the graphs have no loops. |
| Lemma 3.4 | `TopComb.WeakHedetniemi.not_colorable_generalizedBorsukGraph_smul` | proved | For a complex number z of prime order p and pn + 1 < 2m, the generalized Borsuk graph of the multiplication by z on the unit sphere of ℂᵐ has no proper coloring with n colors, for every ε > 0. |
| Lemma 3.4, general form | `TopComb.WeakHedetniemi.not_colorable_generalizedBorsukGraph` | proved | The same for a group of prime order that acts by isometries on a sufficiently connected metric space, if the generator moves every point by at least a fixed positive distance. |
| Lemma 3.5 | `TopComb.WeakHedetniemi.generalizedBorsukGraph.tensorHom` | proved | The identity is a homomorphism from the product of two generalized Borsuk graphs, one of them for an involution, to the generalized Borsuk graph of the product. |
| Lemma 3.6, for the 3-sphere | `TopComb.WeakHedetniemi.exists_tensor_hom_borsukGraph` | proved | If a map from X × Y to a sphere moves almost to the antipode when both self-maps are applied, then the product of the generalized Borsuk graphs of X and Y has a homomorphism to a Borsuk graph of this sphere. |
| Remark 3.8 | `TopComb.WeakHedetniemi.exists_finite_subgraph_not_colorable` | proved | A graph without a proper coloring with n colors has a finite subgraph without such a coloring (De Bruijn and Erdős). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.WeakHedetniemi.poljakRodl_le_five` | [Lean file](../../lib/TopComb/WeakHedetniemi/Main.lean) | [Audit](../../lib/Audit/WeakHedetniemi.lean) |
| `TopComb.WeakHedetniemi.not_tendsto_poljakRodl` | [Lean file](../../lib/TopComb/WeakHedetniemi/Main.lean) | [Audit](../../lib/Audit/WeakHedetniemi.lean) |
| `TopComb.WeakHedetniemi.exists_tensor_colorable_five` | [Lean file](../../lib/TopComb/WeakHedetniemi/Main.lean) | [Audit](../../lib/Audit/WeakHedetniemi.lean) |
| `TopComb.WeakHedetniemi.poljakRodl_mem` | [Lean file](../../lib/TopComb/WeakHedetniemi/PoljakRodl.lean) | [Audit](../../lib/Audit/WeakHedetniemi.lean) |
| `TopComb.WeakHedetniemi.poljakRodl_mono` | [Lean file](../../lib/TopComb/WeakHedetniemi/PoljakRodl.lean) | [Audit](../../lib/Audit/WeakHedetniemi.lean) |
| `TopComb.WeakHedetniemi.poljakRodl_le_self` | [Lean file](../../lib/TopComb/WeakHedetniemi/PoljakRodl.lean) | [Audit](../../lib/Audit/WeakHedetniemi.lean) |
| `TopComb.WeakHedetniemi.exists_map_commuting_twist` | [Lean file](../../lib/TopComb/WeakHedetniemi/EquivariantMap.lean) | [Audit](../../lib/Audit/WeakHedetniemi.lean) |
| `TopComb.WeakHedetniemi.exists_nullhomotopic_commuting_twist` | [Lean file](../../lib/TopComb/WeakHedetniemi/EquivariantMap.lean) | [Audit](../../lib/Audit/WeakHedetniemi.lean) |
| `TopComb.WeakHedetniemi.generalizedBorsukGraph.exists_hom_of_uniformContinuous` | [Lean file](../../lib/TopComb/WeakHedetniemi/GeneralizedBorsukGraph.lean) | [Audit](../../lib/Audit/WeakHedetniemi.lean) |
| `TopComb.WeakHedetniemi.not_colorable_generalizedBorsukGraph_smul` | [Lean file](../../lib/TopComb/WeakHedetniemi/LowerBound.lean) | [Audit](../../lib/Audit/WeakHedetniemi.lean) |
| `TopComb.WeakHedetniemi.not_colorable_generalizedBorsukGraph` | [Lean file](../../lib/TopComb/WeakHedetniemi/LowerBound.lean) | [Audit](../../lib/Audit/WeakHedetniemi.lean) |
| `TopComb.WeakHedetniemi.generalizedBorsukGraph.tensorHom` | [Lean file](../../lib/TopComb/WeakHedetniemi/GeneralizedBorsukGraph.lean) | [Audit](../../lib/Audit/WeakHedetniemi.lean) |
| `TopComb.WeakHedetniemi.exists_tensor_hom_borsukGraph` | [Lean file](../../lib/TopComb/WeakHedetniemi/ProductColoring.lean) | [Audit](../../lib/Audit/WeakHedetniemi.lean) |
| `TopComb.WeakHedetniemi.exists_finite_subgraph_not_colorable` | [Lean file](../../lib/TopComb/WeakHedetniemi/PoljakRodl.lean) | [Audit](../../lib/Audit/WeakHedetniemi.lean) |

## Differences from the paper

The proof is the proof of the paper with one change. In Lemma 2.6 the generator of the cyclic group
of order 2p acts on ℝ⁴ by −1 on a plane and by a rotation on the orthogonal plane, in place of −1 on
a line in ℝ³. So the target of the equivariant maps is S³ and not S². The Borsuk graph of S³ has a
proper coloring with 5 colors, and the one of S² with 4 colors; therefore the bound is 5 in place of
4.

The reason for the change: on the 2-sphere of version 1 the subgroup of order p has exactly two
fixed points. Every equivariant self-map permutes them, so its degree is 1 or −1 modulo p, and it is
not null-homotopic. The maps of Lemma 2.6 are obtained from a null-homotopic equivariant self-map,
which exists for S³. Version 1 cites a theorem on representation spheres (Theorem 2.5) for this
step.

Julius A. Zeiss pointed out this step in “Hedetniemi’s conjecture for Shannon OR-capacity:
counterexamples and asymptotic separation”, arXiv:2610.41977, Section 3.1. The paper reports a
correction that preserves the strategy of Raanes and gives the bound 5, and that it was communicated
to Raanes. The correction is not written out there; the argument with S³ was worked out for the
formalization.

For Lemma 3.4 the formal proof maps the sphere directly to a space of nonconstant functions on the
group, where the paper uses Hom complexes of odd cycles. Both proofs end with the theorem of Dold.

The map to the Borsuk graph of S³ is constructed directly from the estimate for the distance of g y
and −y, without the generalized Borsuk graph of g.


## Not formalized

- The bound 4 of the paper. By the theorem of El-Zahar and Sauer, which is not formalized, the
  values of the Poljak–Rödl function are at least 4 from n = 4 on, so for large n the value is 4 or
  5.
- Lemma 3.3 on equivariant maps to Hom complexes, which the formal proof does not use.
- Theorem 2.5, which is cited from work of Basu and Ghosh.

## Sources consulted

- arXiv:2608.07818v1 (full text)
