# On the gaps between zeros of trigonometric polynomials

Gady Kozma, Ferenc Oravecz, *On the gaps between zeros of trigonometric polynomials*, Real Analysis
Exchange 28(2), 447–454 (2002).

Source: arXiv:math/0601021 — https://arxiv.org/abs/math/0601021

Formalized in this collection; the authors of the paper were not involved.

A real trigonometric polynomial on the torus with symmetric spectrum avoiding 0 has a zero in every
ball of a diameter determined by the spectrum; sharpness results. Theorem 1.

Formalization: Paper package 2503.19729 (ZeroMeanRoots).

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `ZeroMeanRoots.kozma_oravecz_theorem_1` | proved | For finite S ⊂ ℤⁿ with 0 ∉ S and −S = S, a real-valued f = Σ_{λ∈S} c(λ) e^{2πi⟨x,λ⟩} on the flat torus ℝⁿ/ℤⁿ has a zero in every closed ball of diameter D(S) = Σ_{λ∈S} 1/(4‖λ‖₂). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ZeroMeanRoots.kozma_oravecz_theorem_1` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/SpectralBall.lean) | [Audit](../../papers/2503.19729/Audit.lean) |

## Differences from the paper

A closed ball of diameter D is read as a closed ball of radius D/2.

The lifted lemma ZeroMeanRoots.spectral_zero_lift is slightly more general (the real part of any
complex sum with symmetric spectrum vanishes in each ball).


## Not formalized

- Theorems 2 and 3 (sharpness) are not formalized.

## Sources consulted

- https://arxiv.org/abs/math/0601021 (TeX e-print: Theorem 1 and the definition of D(S); read on
  2026-12-21)
- Bibliography of arXiv:2512.23108 (journal reference)
