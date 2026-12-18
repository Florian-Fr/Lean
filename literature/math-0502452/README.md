# Local chromatic number and distinguishing the strength of topological obstructions

Gábor Simonyi, Gábor Tardos, Siniša T. Vrećica, *Local chromatic number and distinguishing the
strength of topological obstructions*, Transactions of the American Mathematical Society 361(2),
889–908; DOI 10.1090/S0002-9947-08-04643-6 (2009).

Source: arXiv:math/0502452 — https://arxiv.org/abs/math/0502452

Formalized in this collection; the authors of the paper were not involved.

Strong and weak topological chromatic obstructions give distinct bounds on local chromatic number.
Theorem 3, the strong-topological-chromaticity lower bound, through the equivariant box-complex
formulation.

Formalization: papers/2509.07247.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3 | `FanCovering.theorem_4_8` | proved | For finite G without isolated vertices and d=e+1≥1 admitting an equivariant map S^d→\|B(G)\|, ψ≥floor(d/2)+3. Def. 4 uses coind(H(G))≥t−2, and §2 explains H(G)≃_{Z/2}\|B(G)\|; set d=t−2 so t≥3 and floor(t/2)+2=floor(d/2)+3. |
| Theorem 3 (coloring form) | `FanCovering.theorem_4_8_coloring` | proved | For each proper coloring a vertex has at least floor(d/2)+2 colors on its open neighborhood, equivalent to the closed-neighborhood bound by adding the vertex's own color. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `FanCovering.theorem_4_8` | [Lean file](../../papers/2509.07247/FanCovering/LocalChromatic.lean) | [Audit](../../papers/2509.07247/Audit.lean) |
| `FanCovering.theorem_4_8_coloring` | [Lean file](../../papers/2509.07247/FanCovering/LocalChromatic.lean) | [Audit](../../papers/2509.07247/Audit.lean) |

## Differences from the paper

Uses B(G) instead of the equivariantly homotopy equivalent H(G), and finite graphs without isolated
vertices (can remove isolated vertices in the nontrivial case). d≥1 corresponds exactly to printed
t≥3.

B(G) is the box complex of arXiv:2509.07247, Section 4.1 (two shores, each empty or with a common
neighbour, completely joined). Its ℤ/2-homotopy equivalence with Hom(K₂, G) is a result from the
literature that is not formalized here. Isolated vertices change neither ψ(G) nor Hom(K₂, G). The
local chromatic number is the paper's Definition 1: the minimum over proper colorings of the largest
number of colors in a closed neighbourhood.

The proof follows Theorem 4.8 of arXiv:2509.07247 and uses the covering theorem of Chase, Chornomaz,
Moran and Yehudayoff in place of Theorem 4 (Ščepin, Izydorek–Jaworowski, Jaworowski) and Lemma 3.1.


## Not formalized

- The paper's construction of weakly but not strongly topologically t-chromatic graphs with extremal
  local chromatic number (§4), separation for arbitrary t (Corollary 9), and examples of local
  chromatic exact values are not mapped to these declarations.
- Theorem 4 (cited from Ščepin, Izydorek–Jaworowski, Jaworowski), Lemma 3.1, Corollary 5, Corollary
  6 (the exact values for Schrijver and generalized Mycielski graphs), Lemmas 4.1, 4.2, 5.1,
  Corollaries 7 and 8 and the constructions of Section 5 are not formalized.

## Sources consulted

- https://arxiv.org/pdf/math/0502452 (v2, Def. 4, Theorem 3, §4, Corollary 9)
- https://www.jstor.org/stable/40302793
- https://www.academia.edu/47354503/Local_chromatic_number_and_distinguishing_the_strength_of_topological_obstructions
  (DOI)
- https://arxiv.org/abs/math/0502452v2 (2007; numbering and statements followed; v2 carries no
  journal reference)
- https://arxiv.org/abs/2509.07247 (Theorem 4.8 and Section 4.1, box complex; reference list for
  venue, volume, issue and pages)
