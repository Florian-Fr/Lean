# Über die Klassen der Sphärenabbildungen I. Große Dimensionen

Hans Freudenthal, *Über die Klassen der Sphärenabbildungen I. Große Dimensionen*, Compositio
Mathematica 5, 299–314 (1938).

Source: https://www.numdam.org/item/CM_1938__5__299_0/ — https://www.numdam.org/item/CM_1938__5__299_0/

Formalized in this collection; the authors of the paper were not involved.

Investigates the homotopy groups of spheres and their stabilization via suspension, as well as the
Hopf invariant in the boundary range. Surjectivity and injectivity in the classical stable range;
the stable stems.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Satz I (surjectivity in classical range) | `TopComb.Freudenthal.sphereSuspensionHom_surjective` | proved | For n≥2 and 1≤i≤2n−1 the suspension π_i(S^n)→π_(i+1)(S^(n+1)) is surjective. |
| Satz II, case 1 (stable range) | `TopComb.Freudenthal.sphereSuspensionHom_injective` | proved | For n≥2 and 1≤i≤2n−2 the same suspension homomorphism is injective. |
| Consequence after Satz II (stable k-stem) | `TopComb.Freudenthal.stableStem_ι_bijective` | proved | The canonical maps from sufficiently far along the k-stem to its stable value are bijective for k≤j, with the implementation reindexing sphere dimension by j+2. |
| Satz I (surjectivity, iterated suspension) | `TopComb.Freudenthal.sphereSuspensionIter_surjective` | proved | The iterated suspension π_{m+1}(S^k) → π_{m+d+1}(S^(k+d)) is surjective for k ≥ 2 and m+1 ≤ 2k−1. |
| Satz II, case 1 (injectivity, iterated suspension) | `TopComb.Freudenthal.sphereSuspensionIter_injective` | proved | The iterated suspension π_{m+1}(S^k) → π_{m+d+1}(S^(k+d)) is injective for k ≥ 2 and m+1 ≤ 2k−2. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Freudenthal.sphereSuspensionHom_surjective` | [Lean file](../../lib/TopComb/Homotopy/Freudenthal/Basic.lean) | [Audit](../../lib/Audit/Homotopy.lean) |
| `TopComb.Freudenthal.sphereSuspensionHom_injective` | [Lean file](../../lib/TopComb/Homotopy/Freudenthal/Basic.lean) | [Audit](../../lib/Audit/Homotopy.lean) |
| `TopComb.Freudenthal.stableStem_ι_bijective` | [Lean file](../../lib/TopComb/Homotopy/Freudenthal/StableStem.lean) | [Audit](../../lib/Audit/Homotopy.lean) |
| `TopComb.Freudenthal.sphereSuspensionIter_surjective` | [Lean file](../../lib/TopComb/Homotopy/Freudenthal/Basic.lean) | [Audit](../../lib/Audit/Homotopy.lean) |
| `TopComb.Freudenthal.sphereSuspensionIter_injective` | [Lean file](../../lib/TopComb/Homotopy/Freudenthal/Basic.lean) | [Audit](../../lib/Audit/Homotopy.lean) |

## Differences from the paper

Lean gives the usual stable-range statement in terms of homomorphisms of pointed sphere homotopy
groups. The printed Sätze I and II also describe the image/kernel using the Hopf invariant in an
adjacent unstable range.

The case n = 1 (π₁(S¹) → π₂(S²)) is not covered by the Lean statements, which assume n ≥ 2. The
proof shows that the meridian map Sⁿ → ΩSⁿ⁺¹ is (2n−1)-connected.


## Not formalized

- Satz I's image characterization at the Hopf-invariant boundary, Satz II cases 2, 3a, 3b, and Satz
  III; the claimed first stable stem identification is not mapped.
- The suspension theorem for (n−1)-connected spaces other than spheres is not formalized.

## Sources consulted

- https://www.numdam.org/item/CM_1938__5__299_0/
- https://webhomes.maths.ed.ac.uk/~v1ranick/papers/freude1.pdf (Sätze I–III, pp. 300–301)
- A. Hatcher, Algebraic Topology, Corollary 4.24 (secondary statement of the suspension theorem for
  spheres)
