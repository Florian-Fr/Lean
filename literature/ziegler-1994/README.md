# Shellability of chessboard complexes

Günter M. Ziegler, *Shellability of chessboard complexes*, Israel Journal of Mathematics 87, 97–110
(1994).

Source: doi:10.1007/BF02772986 — https://doi.org/10.1007/BF02772986

Formalized in this collection; the authors of the paper were not involved.

Establishes vertex decomposability of chessboard complexes and skeleta when the board contains
certain certificate shapes. The rectangular full-board shellability consequence of Theorem 2.3.

Formalization: TopComb library and catalogue.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.3 (rectangular shellability consequence) | `TopBounds.Chessboard.isShellable` | proved-weaker | For 2r−1≤N+1, the classical chessboard complex Δ_(N+1,r), encoded as sigmaCx with e=0, is shellable of dimension r−1; Theorem 2.3 proves vertex decomposability of any finite A with [m]×[2m−1]⊆A⊆[m]×ℤ. |
| Theorem 2.3 (library proof via multiple chessboards) | `TopComb.isShellable_sigmaCx` | proved-weaker | The multiple chessboard shellability theorem specializes by e=0 to the rectangular case; this verifies the catalogue statement independently of the printed vertex-decomposition method. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopBounds.Chessboard.isShellable` | [Lean file](../../catalogue/TopBounds/Chessboard.lean) | [Audit](../../catalogue/Audit.lean) |
| `TopComb.isShellable_sigmaCx` | [Lean file](../../lib/TopComb/Combinatorics/Chessboard/SigmaBridge.lean) | [Audit](../../lib/Audit/Chessboard.lean) |

## Differences from the paper

The printed Theorem 2.3 gives vertex decomposability for boards containing a sufficient rectangle.
Lean proves shellability (weaker conclusion) for full rectangles and a more general family of
multiple chessboards.


## Not formalized

- Vertex decomposability, arbitrary boards with certificate shapes, Theorems 0.1 and 3.3 and
  shellability of the skeleta.

## Sources consulted

- https://www.mi.fu-berlin.de/math/groups/discgeom/ziegler/Publikationen_old/shellability_of_chessboard_complexes/index.html
- https://www.mi.fu-berlin.de/math/groups/discgeom/ziegler/Preprintfiles/033PREPRINT.pdf (Theorem
  2.3, Theorem 3.3)
