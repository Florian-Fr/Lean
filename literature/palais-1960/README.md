# The Classification of G-Spaces

R. S. Palais, *The Classification of G-Spaces*, Memoirs of the American Mathematical Society 36
(1960).

Source: doi:10.1090/memo/0036 — https://doi.org/10.1090/memo/0036

Formalized in this collection; the authors of the paper were not involved.

Classification of compact Lie transformation groups in terms of orbit types and universal spaces.
Covering homotopy theorem in Bredon’s form.

Formalization: TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.4.1 (Covering Homotopy Theorem) | `TopComb.exists_covering_homotopy` | proved | Printed theorem assumes locally compact second countable G-spaces and isovariant initial map, and a homotopy preserving orbit type. Lean requires hereditarily paracompact source quotient, initial equivariant map and orbit-structure preserving homotopy, and yields equivariant lift. |
| Theorem 2.4.1, uniqueness up to self-equivalence (Bredon version) | `TopComb.exists_homeomorph_of_covering_homotopy` | proved | Two lifts differ by a self-equivalence over the orbit space fixing the initial time. |
| Pull-backs along homotopic maps (Bredon Theorem II.7.4) | `TopComb.exists_equivariantHomeomorph_pullback_of_homotopy` | proved | For a compact Lie group G, a G-space Y and a Hausdorff hereditarily paracompact B with an orbit structure, maps f₀, f₁ : B → Y/G homotopic through an orbit-structure preserving homotopy have pull-backs f₀*Y and f₁*Y equivalent over B. |
| Classification, part (i) (Bredon Theorem II.9.7(i)) | `TopComb.IsNUniversal.exists_equivariantHomeomorph_pullback` | proved | For compact G and an n-universal G-space Y of type S, a metrizable G-space X of type S with dim X/G ≤ n is equivalent over X/G to the pull-back f*Y along an orbit-structure preserving map f : X/G → Y/G. |
| Classification, part (ii) (Bredon Theorem II.9.7(ii)) | `TopComb.IsNUniversal.exists_equivariantHomeomorph_pullback_iff` | proved | For a compact Lie group G, a metrizable n-universal Y and a metrizable W of covering dimension ≤ n−1, maps f₀, f₁ : W → Y/G inducing the same orbit structure have equivalent pull-backs over W if and only if they are homotopic through orbit-structure preserving maps. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_covering_homotopy` | [Lean file](../../lib/TopComb/TransformationGroups/CoveringHomotopy.lean) | [Audit](../../lib/Audit/CoveringHomotopy.lean) |
| `TopComb.exists_homeomorph_of_covering_homotopy` | [Lean file](../../lib/TopComb/TransformationGroups/CoveringHomotopy.lean) | [Audit](../../lib/Audit/CoveringHomotopy.lean) |
| `TopComb.exists_equivariantHomeomorph_pullback_of_homotopy` | [Lean file](../../lib/TopComb/TransformationGroups/CoveringHomotopy.lean) | [Audit](../../lib/Audit/CoveringHomotopy.lean) |
| `TopComb.IsNUniversal.exists_equivariantHomeomorph_pullback` | [Lean file](../../lib/TopComb/TransformationGroups/Classification.lean) | [Audit](../../lib/Audit/Classification.lean) |
| `TopComb.IsNUniversal.exists_equivariantHomeomorph_pullback_iff` | [Lean file](../../lib/TopComb/TransformationGroups/Classification.lean) | [Audit](../../lib/Audit/Classification.lean) |

## Differences from the paper

The Bredon formulation is expressed using a hereditary paracompactness assumption on the quotient
and orbit-structure equality rather than explicit locally compact second countable assumptions.

An orbit structure is a function to the orbit types of G; a homotopy F′ : X/G × I → Y/G preserves it
when F′(q,t) has the orbit type of q, and an equivariant homotopy covers F′ when its orbits are
F′(G(x),t). Uniqueness is stated as F₂ = F₁ ∘ ψ for an equivariant self-homeomorphism ψ of X × I
covering the identity of X/G × I and equal to the identity on X × {0}.

The classification follows Bredon’s Theorem II.9.7 with n-universality as in Bredon’s Definition
II.9.6 (TopComb.IsNUniversal); universe levels of the spaces are fixed as in the book package.


## Not formalized

- The memoir’s classification in §§2.6–2.7 in its own generality (beyond Bredon’s Theorem II.9.7)
  and its other results have not been compared with the library.

## Sources consulted

- https://portal.mardi4nfdi.de/wiki/The_classification_of_%F0%9D%90%BE-spaces
- https://ncatlab.org/nlab/files/Palais_ClassificationOfGSpaces.pdf#page=56 (Theorem 2.4.1)
- https://ncatlab.org/nlab/files/Palais_ClassificationOfGSpaces.pdf#page=64 (§2.6 classification
  theorem)
- G. E. Bredon, Introduction to Compact Transformation Groups (Academic Press, 1972), Theorems
  II.7.3, II.7.4 and II.9.7 (statement forms used by the library; book package theorem_II_7_3,
  theorem_II_7_4, theorem_II_9_7_part1, theorem_II_9_7_part2)
