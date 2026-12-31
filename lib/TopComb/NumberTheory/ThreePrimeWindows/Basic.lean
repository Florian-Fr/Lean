module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Totient

/-!
# Three primes in proportional windows: shared definitions

Definitions only (no theorems), shared by all files of
`TopComb.NumberTheory.ThreePrimeWindows`:

* `ePhase x = exp(2πix)` and the exponential sum `expSum f M θ = Σ_{1 ≤ j ≤ M} f(j) e(-jθ)`;
* `restrNorm f M q = (1/(4M)) Σ_{γ < 4M} |expSum f M (γ/(4M))|^q`, the normalised `L^q` norm (to
  the power `q`) of the Fourier transform on `ℤ/4Mℤ` of a function supported on `[1, M]`;
* `APAvgLower f M η c`: on every arithmetic progression in `[1, M]` with at least `η M` terms, the
  sum of `f` is at least `c` times the number of terms;
* `conv3 f₁ f₂ f₃ M J`: the number of representations `J = j₁ + j₂ + j₃`, `j_i ∈ [1, M]`,
  weighted by `f₁(j₁) f₂(j₂) f₃(j₃)`;
* the Selberg (enveloping) sieve for one linear form `j ↦ W j + B` in the normalisation of
  Green–Tao: `sieveH W q = μ(q)²/φ(q)` for `q` coprime to `W` (otherwise `0`),
  `sieveG W R = Σ_{q ≤ R} sieveH W q`, the weights `sieveLambda W R d`
  `= μ(d) (d/φ(d)) G_{Wd}(R/d) / G_W(R)` for `d` coprime to `W`, and
  `sieveWeight W B R j = G_W(R) (Σ_{d ∣ Wj+B, d ≤ R} λ_d)²`;
* `primeWeight W B R j = G_W(R) 1_{Wj+B prime}`.

## References

* B. Green, T. Tao, *Restriction theory of the Selberg sieve, with applications*,
  arXiv:math/0405581, Section 3 and Appendix A (the enveloping sieve `β_R` for `F(j) = Wj + B`).
* K. Matomäki, J. Maynard, X. Shao, *Vinogradov's theorem with almost equal summands*,
  arXiv:1610.02017, Sections 3 and 4.
* X. Shao, M. W. Xu, *A robust version of Freiman's `3k - 4` theorem and applications*,
  arXiv:1711.11060.
-/

@[expose] public section

open Finset Real

namespace TopComb.NumberTheory.ThreePrimeWindows

/-- The additive character `e(x) = exp(2πix)`. -/
noncomputable def ePhase (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

/-- The exponential sum `Σ_{1 ≤ j ≤ M} f(j) e(-jθ)` of `f` restricted to `[1, M]`. -/
noncomputable def expSum (f : ℕ → ℝ) (M : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ Icc 1 M, (f j : ℂ) * ePhase (-((j : ℝ) * θ))

/-- `(1/(4M)) Σ_{γ < 4M} |expSum f M (γ/(4M))|^q`: the `q`-th power of the normalised `L^q` norm of
the Fourier transform on `ℤ/4Mℤ` of `f` restricted to `[1, M]`. -/
noncomputable def restrNorm (f : ℕ → ℝ) (M : ℕ) (q : ℝ) : ℝ :=
  (∑ γ ∈ range (4 * M), ‖expSum f M ((γ : ℝ) / (4 * M))‖ ^ q) / (4 * M)

/-- On every arithmetic progression `a, a + d, …, a + d (k - 1)` in `[1, M]` with `k ≥ η M` terms,
the sum of `f` is at least `c k`. -/
def APAvgLower (f : ℕ → ℝ) (M : ℕ) (η c : ℝ) : Prop :=
  ∀ a d k : ℕ, 1 ≤ a → 1 ≤ d → 1 ≤ k → a + d * (k - 1) ≤ M → η * M ≤ k →
    c * k ≤ ∑ i ∈ range k, f (a + d * i)

/-- The weighted number of representations `J = j₁ + j₂ + j₃` with `j₁, j₂, j₃ ∈ [1, M]`. -/
noncomputable def conv3 (f₁ f₂ f₃ : ℕ → ℝ) (M J : ℕ) : ℝ :=
  ∑ j₁ ∈ Icc 1 M, ∑ j₂ ∈ Icc 1 M, ∑ j₃ ∈ Icc 1 M,
    if j₁ + j₂ + j₃ = J then f₁ j₁ * f₂ j₂ * f₃ j₃ else 0

/-- The sieve density `h_W(q) = μ(q)²/φ(q)` for `q` coprime to `W`, and `0` otherwise. -/
noncomputable def sieveH (W q : ℕ) : ℝ :=
  if q.Coprime W then ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) else 0

/-- `G_W(R) = Σ_{1 ≤ q ≤ R} h_W(q)`. -/
noncomputable def sieveG (W R : ℕ) : ℝ := ∑ q ∈ Icc 1 R, sieveH W q

/-- The Selberg weights `λ_d = μ(d) (d/φ(d)) G_{Wd}(⌊R/d⌋) / G_W(R)` for `d` coprime to `W`
(Green–Tao, Lemma 7.8, with `γ(d) = φ(d)/d`), and `0` for `d` not coprime to `W`. -/
noncomputable def sieveLambda (W R d : ℕ) : ℝ :=
  if d.Coprime W then
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((d : ℝ) / (d.totient : ℝ)) *
      sieveG (W * d) (R / d) / sieveG W R
  else 0

/-- The enveloping sieve `β_R(j) = G_W(R) (Σ_{d ∣ Wj+B, d ≤ R} λ_d)²` of Green–Tao for the linear
form `j ↦ W j + B`. -/
noncomputable def sieveWeight (W B R j : ℕ) : ℝ :=
  sieveG W R * (∑ d ∈ (W * j + B).divisors.filter (· ≤ R), sieveLambda W R d) ^ 2

/-- The weighted prime indicator `G_W(R) 1_{Wj+B prime}`. -/
noncomputable def primeWeight (W B R j : ℕ) : ℝ :=
  if (W * j + B).Prime then sieveG W R else 0

end TopComb.NumberTheory.ThreePrimeWindows
