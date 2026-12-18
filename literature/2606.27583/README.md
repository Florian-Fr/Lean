# A problem of intersection of balls in normed space

D. A. Ilyukhin, *A problem of intersection of balls in normed space*, arXiv preprint (25 June 2026).

Source: arXiv:2606.27583 — https://arxiv.org/abs/2606.27583

Formalized in this collection; the authors of the paper were not involved.

Topological properties of finite intersections of small open balls outside a larger closed ball in a
finite-dimensional normed space. Lemmas 3.1 and 3.3 and Theorems 3.5 (for normed planes) and 3.6:
contractibility of a nonempty finite intersection of small open balls outside a larger closed ball.

Formalization: papers/2607.18447.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Lemma 3.1 | `NormedGH.contractibleSpace_ball_diff_closedBall` | proved | A stronger form: in any real normed space (not necessarily finite-dimensional), for r < R the set B(x; r) ∖ B̄(0; R), if nonempty, is contractible. The large ball is centred at 0; the paper's centre x_B is reached by a translation. |
| Lemma 3.3 | `NormedGH.convex_cone_ball_diff_closedBall` | proved | In a two-dimensional real normed space, for r < R the cone {w : τw ∈ B(x; r) ∖ B̄(0; R) for some τ > 0} of directions from the centre 0 of the large ball is convex; this is the convex cone property of Definition 3.2 for these balls. |
| Theorem 3.5 (normed planes) | `NormedGH.contractibleSpace_iInter_ball_diff_closedBall_of_finrank_eq_two` | proved | For a two-dimensional real normed space and a nonempty finite family of open balls B(xᵢ; rᵢ) with rᵢ < R, the set (⋂ᵢ B(xᵢ; rᵢ)) ∖ B̄(0; R), if nonempty, is contractible. The paper states the theorem for every space with the convex cone property; the plane case is the one given by Lemma 3.3. |
| Theorem 3.6 | `NormedGH.contractibleSpace_iInter_ball_diff_closedBall_prod` | proved | The space is P × ℝᵏ with P a two-dimensional real normed space and the norm ‖(u, z)‖ = max(‖u‖, \|z₁\|, …, \|z_k\|), for every k; the conclusion is that of Theorem 3.5. The paper writes the proof for k = 1. |
| Intersection property (application of Theorem 3.5) | `NormedGH.lemma_4_3` | proved | The citing paper's Lemma 4.3 with radius bound t=ρ. |
| Intersection property (application of Theorem 3.6) | `NormedGH.lemma_4_4` | proved | The citing paper's Lemma 4.4, with t=ρ in the cylindrical norm. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `NormedGH.contractibleSpace_ball_diff_closedBall` | [Lean file](../../papers/2607.18447/NormedGH/Planar.lean) | [Audit](../../papers/2607.18447/Audit.lean) |
| `NormedGH.convex_cone_ball_diff_closedBall` | [Lean file](../../papers/2607.18447/NormedGH/Planar.lean) | [Audit](../../papers/2607.18447/Audit.lean) |
| `NormedGH.contractibleSpace_iInter_ball_diff_closedBall_of_finrank_eq_two` | [Lean file](../../papers/2607.18447/NormedGH/Planar.lean) | [Audit](../../papers/2607.18447/Audit.lean) |
| `NormedGH.contractibleSpace_iInter_ball_diff_closedBall_prod` | [Lean file](../../papers/2607.18447/NormedGH/Cylindrical.lean) | [Audit](../../papers/2607.18447/Audit.lean) |
| `NormedGH.lemma_4_3` | [Lean file](../../papers/2607.18447/NormedGH/Planar.lean) | [Audit](../../papers/2607.18447/Audit.lean) |
| `NormedGH.lemma_4_4` | [Lean file](../../papers/2607.18447/NormedGH/Cylindrical.lean) | [Audit](../../papers/2607.18447/Audit.lean) |

## Differences from the paper

Theorem 3.5 is stated for two-dimensional real normed spaces only; the theorem for an arbitrary
space with the convex cone property is not stated. The large ball is centred at 0 throughout, the
general centre being reached by a translation.

The proof follows the paper, except that the contraction of Theorem 3.5 uses a continuous choice of
a point on each ray (from a partition of unity) instead of the midpoints of Lemma 3.4.

The formalization is in the package of arXiv:2607.18447, where these results give Lemmas 4.3 and 4.4
of that paper.


## Not formalized

- Theorem 3.5 for general normed spaces with the convex cone property and Lemma 3.4 (continuity of
  the entry and exit times) are not formalized as stated.

## Sources consulted

- https://arxiv.org/abs/2606.27583 (search metadata/abstract)
- papers/2607.18447/README.md and cited proof docstrings (bibliographic cross-check; not an
  independent paper-text reading)
- https://arxiv.org/abs/2606.27583v1 (Lemmas 3.1, 3.3, 3.4, Definition 3.2, Theorems 3.5–3.6;
  statements compared; the PDF spells the author's name Daniil Iliukhin)
