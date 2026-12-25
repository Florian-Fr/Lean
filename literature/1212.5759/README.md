# On the Lazarev–Lieb Extension of the Hobby–Rice Theorem

Vermont Rutherfoord, *On the Lazarev–Lieb Extension of the Hobby–Rice Theorem*, arXiv preprint (v1,
23 December 2012).

Source: arXiv:1212.5759 — https://arxiv.org/abs/1212.5759

Formalized in this collection; the authors of the paper were not involved.

Finitely many L¹ functions on [0,1] are annihilated by e^{iθ} for a smooth real phase θ, with a
W^{1,1} bound on the multiplier; for other norms no such bound holds. Theorems 2 and 8 and Corollary
4.

Formalization: TopComb library (Theorem 8); paper package 1906.04417 (NonlinearLL); the conclusions
are credited to the paper, the proof and the sharper constant are from arXiv:1906.04417.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `NonlinearLL.exists_real_phase_w11_le` | proved | For f₁, …, fₙ integrable on [0,1] there is θ, C^∞ on [0,1], with ∫₀¹ f_j e^{iθ} = 0 for all j. |
| Corollary 4 | `NonlinearLL.exists_real_phase_w11_le` | proved | The same θ satisfies ‖e^{iθ}‖_{W^{1,1}} ≤ 1 + 2πn, which implies the printed bound 5πn + 1; θ is moreover monotone. |
| Theorem 8 | `TopComb.HobbyRice.exists_norm_eq_lt_annihilatorEnergy` | proved | For p > 1 and a norm N such that some f ∈ L¹ has 0 < N(Υₙf) < ∞ for all n and positive least energy ρ(f), for all l, K > 0 there is g with N(g) = l and ρ(g) > K. Here ρ(g) is the infimum of ∫₀¹\|θ′\|ᵖ over the smooth real θ with ∫₀¹ g e^{iθ} = 0. |
| Theorem 8 for the L¹ norm | `TopComb.HobbyRice.exists_l1Norm_eq_lt_annihilatorEnergy` | proved | The hypothesis on f holds for the L¹ norm; for p > 1 the energy has no bound in terms of the L¹ norm. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `NonlinearLL.exists_real_phase_w11_le` | [Lean file](../../papers/1906.04417/NonlinearLL/RealPhase.lean) | [Audit](../../papers/1906.04417/Audit.lean) |
| `TopComb.HobbyRice.exists_norm_eq_lt_annihilatorEnergy` | [Lean file](../../lib/TopComb/HobbyRice/PhaseEnergy.lean) | [Audit](../../lib/Audit/PhaseEnergy.lean) |
| `TopComb.HobbyRice.exists_l1Norm_eq_lt_annihilatorEnergy` | [Lean file](../../lib/TopComb/HobbyRice/PhaseEnergy.lean) | [Audit](../../lib/Audit/PhaseEnergy.lean) |

## Differences from the paper

The constant 1 + 2πn and the monotonicity of θ come from Corollary 1.4 of arXiv:1906.04417 and are
stronger than printed; they are not attributed to this paper.

L¹ data are encoded as interval-integrable functions on [0,1]; W^{1,1} is ∫|g| + ∫|g′| with the
derivative within [0,1], as in the paper.

The proof goes through the lifting construction of arXiv:1906.04417, not the paper's argument; the
conclusions are credited to the paper.

In Theorem 8 the norm N is any positively homogeneous function with values in [0, ∞], and ρ is an
infimum in [0, ∞].


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://arxiv.org/abs/1212.5759v1 (TeX and PDF: Theorem 2, Corollary 4 and Theorem 8; read on
  2026-12-21)
