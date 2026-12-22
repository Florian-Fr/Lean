# On the Lazarev–Lieb Extension of the Hobby–Rice Theorem

Vermont Rutherfoord, *On the Lazarev–Lieb Extension of the Hobby–Rice Theorem*, arXiv preprint (v1,
23 December 2012).

Source: arXiv:1212.5759 — https://arxiv.org/abs/1212.5759

Formalized in this collection; the authors of the paper were not involved.

Finitely many L¹ functions on [0,1] are annihilated by e^{iθ} for a smooth real phase θ, with a
W^{1,1} bound on the multiplier; for other norms no such bound holds. Theorem 2 and Corollary 4.

Formalization: Paper package 1906.04417 (NonlinearLL); the conclusions are credited to the paper,
the proof and the sharper constant are from arXiv:1906.04417.

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `NonlinearLL.exists_real_phase_w11_le` | proved | For f₁, …, fₙ integrable on [0,1] there is θ, C^∞ on [0,1], with ∫₀¹ f_j e^{iθ} = 0 for all j. |
| Corollary 4 | `NonlinearLL.exists_real_phase_w11_le` | proved | The same θ satisfies ‖e^{iθ}‖_{W^{1,1}} ≤ 1 + 2πn, which implies the printed bound 5πn + 1; θ is moreover monotone. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `NonlinearLL.exists_real_phase_w11_le` | [Lean file](../../papers/1906.04417/NonlinearLL/RealPhase.lean) | [Audit](../../papers/1906.04417/Audit.lean) |

## Differences from the paper

The constant 1 + 2πn and the monotonicity of θ come from Corollary 1.4 of arXiv:1906.04417 and are
stronger than printed; they are not attributed to this paper.

L¹ data are encoded as interval-integrable functions on [0,1]; W^{1,1} is ∫|g| + ∫|g′| with the
derivative within [0,1], as in the paper.

The proof goes through the lifting construction of arXiv:1906.04417, not the paper's argument; the
conclusions are credited to the paper.


## Not formalized

- Theorem 8 (no such bound for p > 1 and other norms) is not formalized.

## Sources consulted

- https://arxiv.org/abs/1212.5759v1 (TeX and PDF: Theorem 2, Corollary 4 and Theorem 8; read on
  2026-12-21)
