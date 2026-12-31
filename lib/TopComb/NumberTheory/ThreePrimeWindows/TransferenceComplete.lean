module

public import TopComb.NumberTheory.ThreePrimeWindows.Transference
public import TopComb.NumberTheory.ThreePrimeWindows.DenseThreeSum

/-!
# Transference at density threshold 23/50

The transference principle `conv3_ge_transference_of` assumes the bounded case
`DenseThreeSum (23 / 50)`. That case is `conv3_ge_dense`, a consequence of the robust Freiman
`3k − 4` theorem of Shao and Xu (arXiv:1711.11060). Combining the two removes the hypothesis.

* `denseThreeSum_twentyThree_fifties`: the bounded case at threshold `23/50`.
* `conv3_ge_transference`: for functions `0 ≤ f_i ≤ ν_i` on `[1, M]` whose majorants are
  Fourier-uniform, which satisfy a restriction estimate and whose averages on long arithmetic
  progressions exceed `23/50 + ε`, the convolution `conv3 f₀ f₁ f₂ M J` is at least `c M²` for every
  `J ∈ [M/2, M]` (Matomäki, Maynard and Shao, arXiv:1610.02017, Proposition 3.1, with threshold
  `23/50` in place of `1/3`).
-/

@[expose] public section

open Finset

namespace TopComb.NumberTheory.ThreePrimeWindows

/-- The bounded case of the transference principle at threshold `23/50`. -/
theorem denseThreeSum_twentyThree_fifties : DenseThreeSum (23 / 50) :=
  fun _ hε => conv3_ge_dense hε

/-- The transference principle with threshold `23/50`, without hypotheses on the bounded case. -/
theorem conv3_ge_transference {q K ε : ℝ} (hq₂ : 2 < q) (hq₃ : q < 3) (hK : 1 ≤ K)
    (hε : 0 < ε) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ f ν : Fin 3 → ℕ → ℝ,
      (∀ i, ∀ j ∈ Icc 1 M, 0 ≤ f i j ∧ f i j ≤ ν i j) →
      (∀ i, APAvgLower (f i) M η (23 / 50 + ε)) →
      (∀ i, ∀ γ ∈ range (4 * M), ‖expSum (ν i) M ((γ : ℝ) / (4 * M)) -
          expSum (fun _ => 1) M ((γ : ℝ) / (4 * M))‖ ≤ η * M) →
      (∀ i, restrNorm (f i) M q ≤ K ^ q * (M : ℝ) ^ (q - 1)) →
      ∀ J : ℕ, M ≤ 2 * J → J ≤ M → c * (M : ℝ) ^ 2 ≤ conv3 (f 0) (f 1) (f 2) M J :=
  conv3_ge_transference_of denseThreeSum_twentyThree_fifties hq₂ hq₃ hK hε

end TopComb.NumberTheory.ThreePrimeWindows
