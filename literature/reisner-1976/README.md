# Cohen–Macaulay quotients of polynomial rings

Gerald Allen Reisner, *Cohen–Macaulay quotients of polynomial rings*, Adv. Math. 21 (1976), 30–49.

Source: doi:10.1016/0001-8708(76)90114-6 — https://doi.org/10.1016/0001-8708(76)90114-6

Formalized in this collection; the authors of the paper were not involved.

The simplicial complexes whose face ring over a field is Cohen–Macaulay. Theorem 1 with all three
conditions, and Remark 3 on the dependence on the characteristic of the field.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, (1) ⇔ (3) | `TopComb.FaceRing.ringIsCohenMacaulay_stanleyReisnerRing_iff` | proved | The face ring over a field k is Cohen–Macaulay if and only if the reduced homology over k of the complex and of all links vanishes below the dimension. |
| Theorem 1, (2) ⇔ (3) | `TopComb.isCohenMacaulay_iff_link_singleton` | proved | The condition on all links holds if and only if the homology of the complex vanishes below its dimension and the links of the vertices satisfy the condition. |
| Remark 3 | `TopComb.MonomialIdeals.ringIsCohenMacaulay_projectivePlaneSix_iff` | proved | The face ring of the projective plane with six vertices is Cohen–Macaulay if and only if the characteristic of k is not 2. |
| Corollary, p. 35, criterion | `TopComb.LocalHomology.isCohenMacaulay_iff_isBuchsbaum` | proved | A complex is Cohen–Macaulay if and only if it is Buchsbaum and its reduced homology vanishes below the dimension. |
| Corollary, p. 35, manifolds | `TopComb.LocalHomology.isBuchsbaum_of_chartedSpace` | proved | A triangulated manifold is Buchsbaum. With the preceding statement only the homology of the complex itself has to be tested for a manifold. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FaceRing.ringIsCohenMacaulay_stanleyReisnerRing_iff` | [Lean file](../../lib/TopComb/FaceRing/CohenMacaulayRing.lean) | [Audit](../../lib/Audit/FaceRing.lean) |
| `TopComb.isCohenMacaulay_iff_link_singleton` | [Lean file](../../lib/TopComb/CohenMacaulay/Basic.lean) | [Audit](../../lib/Audit/CohenMacaulay.lean) |
| `TopComb.MonomialIdeals.ringIsCohenMacaulay_projectivePlaneSix_iff` | [Lean file](../../lib/TopComb/MonomialIdeals/ProjectivePlaneSix.lean) | [Audit](../../lib/Audit/MonomialIdeals.lean) |
| `TopComb.LocalHomology.isCohenMacaulay_iff_isBuchsbaum` | [Lean file](../../lib/TopComb/LocalHomology/Buchsbaum.lean) | [Audit](../../lib/Audit/LocalHomologyPolyhedra.lean) |
| `TopComb.LocalHomology.isBuchsbaum_of_chartedSpace` | [Lean file](../../lib/TopComb/LocalHomology/Buchsbaum.lean) | [Audit](../../lib/Audit/LocalHomologyPolyhedra.lean) |

## Differences from the paper

The vertex set is any finite set. The empty face is included among the faces, so the complex itself
is one of the links.

Condition (2) speaks of Cohen–Macaulay face rings of the links of the vertices. In Lean the
homological condition for these links is used. The first statement identifies both.

The proof is different. The paper treats fields of positive characteristic first and obtains the
case of characteristic zero from Theorem 3. Lean treats all fields together and uses linear systems
of parameters with integer coefficients.


## Not formalized

- Theorem 3: the corresponding equivalences for the face ring over the ring of integers.
- Theorem 2 and the lemmas on Cohen–Macaulay rings of positive characteristic.

## Sources consulted

- Adv. Math. 21 (1976), 30–49 (full text; Theorem 1 on p. 30, the corollary and Remark 3 on pp.
  35–36, Theorems 2 and 3 on pp. 41 and 45)
