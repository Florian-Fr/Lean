# Optimal colored Tverberg in Lean

Formalization of the main results of

> P. V. M. Blagojević, B. Matschke, G. M. Ziegler,
> *Optimal bounds for the colored Tverberg problem*,
> Journal of the European Mathematical Society 17 (2015), 739–754,
> [arXiv:0910.4987](https://arxiv.org/abs/0910.4987).

The proofs are part of the shared `TopComb` library. They use the library's
deleted-product obstruction theorem together with the BMZ cell combinatorics, orientations,
reference map, and signed evaluation. There is no axiom, `sorry`, or unproved
mathematical input in the public results.

## Main statement

For a prime `r`, suppose the vertices of an `N`-simplex have a coloring `col`,
every color class has at most `r-1` vertices, and

\[
N \ge (r-1)(d+1).
\]

Every map to `R^d` that is continuous on the rainbow complex has `r` nonempty,
pairwise disjoint rainbow faces whose images have a common point. A rainbow
face is a finite vertex set on which `col` is injective. The map is represented
as a function on the ambient barycentric coordinate space; continuity is
required only on the specified complex.

`optimal_colored_tverberg` permits `d=0`, an arbitrary color type with decidable
equality, and every `N` above the threshold. `optimal_colored_tverberg_simplex`
is the form for maps continuous on the whole simplex.

## Public results

All declarations below are in namespace `TopComb`.

| Paper result or interface | Declaration | Module |
| --- | --- | --- |
| Theorem 2.2, standard coloring in positive target dimension | `bmz_core` | `Core` |
| Theorem 2.1, arbitrary coloring, with the strengthened domain and dimension range above | `optimal_colored_tverberg` | `Main` |
| Whole-simplex formulation | `optimal_colored_tverberg_simplex` | `Main` |
| The interface `BMZStatement` used in Section 9 of arXiv:1401.0690, for prime multiplicities | `exists_colored_tverberg_partition` | `Main` |
| Corollary 2.3, the prime-successor partition conclusion | `colored_tverberg_of_succ_prime` | `Corollaries` |
| Corollary 2.4(i), the factor-two bound for arbitrary multiplicities | `colored_tverberg_two_mul` | `Bertrand` |
| Nonzero obstruction, deleted-product formulation of the nonexistence argument | `not_isEqCoboundary_bmz` | `NonCoboundary` |
| No symmetric-group equivariant map to the representation sphere | `not_exists_srMap_bmz` | `Core` |

The Corollary 2.3 declaration gives `r-1` rainbow parts from `(r-1)(d+1)`
vertices when `r` is prime. It states the partition-existence conclusion
directly; the optimization functions `t` and `tt` are not introduced.
Corollary 2.4(i) says that for every `r≥2`, `d+1` colors with at least `2r-2`
vertices in each class suffice for an `r`-part rainbow partition. Its proof uses
Mathlib's Bertrand postulate, the prime-successor result, and restriction to
selected vertices and parts.

`BMZStatement` has the finite-color, whole-simplex form used by
`TopComb.Tverberg.Constraints`. Its proof is `exists_colored_tverberg_partition`. The stronger
arbitrary-color-type, rainbow-domain statement is available directly as
`optimal_colored_tverberg`.

## Proof

Write `m=r-1` and `N=m(d+1)`. The standard coloring has `d+1` blocks of `m`
vertices and one singleton-color vertex. The full rainbow deleted product
uses the constant dimension bound `N`; it does not impose separate dimension
bounds on the factors.

The reference affine map sends the ordinary colors to the vertices of a
`d`-simplex and the distinguished vertex to its barycenter. Its coincidences
are classified explicitly: one factor is the distinguished vertex and each
other factor contains exactly one vertex of each ordinary color. The
Jacobian calculation and the general-position assertion are proved for this
specific map.

For an integral cellular cochain `ψ`, define

\[
L(\psi)=\sum_{\text{top cells }\mu}\varepsilon(\mu)\psi(\mu).
\]

The sign `ε` combines the product orientation with the permutation signs of
the color assignments. Deletion of an ordinary-color vertex produces two
cofaces with opposite contributions. Deletion of the distinguished vertex
produces `r` equal contributions. The remaining summand is invariant under
the free action of `S_r`, so

\[
r\,r!\mid L(\delta c)
\]

for every equivariant cochain `c`.

On the reference intersection cocycle, every special cell contributes the
same sign `κ`, where `κ²=1`. A proved bijection counts the special cells:

\[
L(\phi_{f_0})=\kappa\,r!\,((r-1)!)^d.
\]

This integer is not divisible by `r r!` when `r` is prime. Consequently the
reference cocycle is not an equivariant coboundary. The library theorem
`Obstruction.isEqCoboundary_phi_of_srMap` turns this into nonexistence of an
equivariant map to the representation sphere. A continuous map without a
rainbow Tverberg partition would give such a map through its normalized
deleted-product test map.

The reduction to arbitrary colorings pads the coloring into the standard one
in a larger target dimension. Added mass coordinates force all coincidence
points back onto the original vertex set. Tietze extension handles a map
defined only on the rainbow complex. Restricting to a face handles larger
ambient simplices. The padding also covers `d=0`.

## Module organization

| Modules | Role |
| --- | --- |
| `Rainbow`, `Cells`, `Owner`, `ColorRows`, `Facets` | Rainbow faces, row ownership, missing colors, insertion/deletion |
| `Special`, `Count` | Special-cell combinatorics and factorial count |
| `Config`, `Jacobian`, `GeneralPosition` | Reference map, coincidence classification, local intersection signs |
| `Orientation`, `Sign`, `BoundarySign`, `SpecialSign` | Orientation identities and all boundary/reference signs |
| `CycleDefs`, `Reindex`, `Orbit`, `OrbitSum`, `Cycle`, `Evaluation`, `Arithmetic` | Finite evaluation, coboundary divisibility, and prime arithmetic |
| `NonCoboundary`, `Core` | Nonzero obstruction and standard-coloring theorem |
| `Statement`, `Packing`, `Extension`, `Reduction`, `Main` | General coloring, arbitrary simplex size, and public interfaces |
| `SuccPrime`, `Corollaries`, `Bertrand` | Prime-successor and factor-two corollaries |
| `SkeletonTverberg`, `RainbowExtension`, `BaranyLarman`, `BaranyLarmanPrime` | Cases of the conjecture of Bárány and Larman; `r` prime from the theorem on the `d`-skeleton (arXiv:2609.37876) |
| `FourParts/` | Points in `ℝ^d`, `d ≥ 3`, without a colored Tverberg partition into four parts (arXiv:2609.37876, Section 3) |
| `SubgroupOrbit`, `CyclicArithmetic`, `CyclicCycle`, `CyclicNonCoboundary`, `CyclicCore` | Cyclic `ℤ/r` obstruction (Lemma 4.3 of arXiv:1806.02484) |

## Use in Tverberg plus constraints

The package [`papers/1401.0690`](../../../papers/1401.0690) uses `exists_colored_tverberg_partition`
for `TverbergConstraints.theorem_9_1`, `theorem_9_2` and `theorem_9_3`; the generic
deduction lemmas in `TopComb.Tverberg.Constraints` take `BMZStatement` as a hypothesis.

## Fidelity

- `BMZStatement` keeps the form used by *Tverberg plus constraints* (`Fin c` colors,
  continuity on the whole simplex), confirmed by the maintainer. The stronger form
  (any color type, continuity only on the rainbow complex) is
  `optimal_colored_tverberg`.
- Corollary 2.3 is stated in partition-existence form,
  `colored_tverberg_of_succ_prime`, without the functions `t`, `tt` and without
  a lower bound, confirmed by the maintainer.
- The reduction from arbitrary colorings to the standard coloring pads to target
  dimension `d+k`, where `k` is the number of used colors, confirmed by the maintainer.

## Scope

This formalizes the optimal colored Tverberg theorem, the prime-successor
corollary (Corollary 2.3), and the factor-two bound of Corollary 2.4(i).
The nonexistence result is about the symmetric-group action on the deleted
product; a cyclic-group deleted-join version is not formalized.

The implementation does not cover Proposition 3.2, the existence direction of
Proposition 3.3, the prime-gap asymptotic in Corollary 2.4(ii), or the external
combinatorial-geometry applications in Corollaries 2.5–2.7.

## Verification

From `lib/`, with the pinned dependencies available:

```bash
scripts/verify-colored-tverberg.sh
```

This builds every module in this directory with `autoImplicit=false`,
`warn.sorry=true`, and `warningAsError=true`, runs the guarded public statement
and transitive axiom audit, and replays each module of this directory
separately through Lean's kernel. The guarded audit permits only `propext`, `Classical.choice`,
and `Quot.sound`.

See [`Audit/ColoredTverberg.lean`](../../Audit/ColoredTverberg.lean) and
[`Audit/ColoredTverberg.verification.log`](../../Audit/ColoredTverberg.verification.log).
`papers/1401.0690`, which uses these results, has its own `scripts/verify.sh` and
`verification.log`.

Dependencies are pinned to Lean 4.36.0, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and TauCeti
`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`.
