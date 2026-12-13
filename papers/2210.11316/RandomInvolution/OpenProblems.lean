module

public import RandomInvolution.ZtildeHomology
public import RandomInvolution.Theorem17Singular

@[expose] public section

/-!
# Conjecture 4 and the questions of §8

The problems that arXiv:2210.11316 leaves open, stated as propositions.

* `Conjecture4`: the random Borsuk–Ulam theorem (Theorem 3) for maps to `ℝ^{2d+1}`;
* `QuestionIntegerVanishing`: the first question of §8, whether the rational homology vanishing of
  Theorem 9 holds with integer coefficients;
* `QuestionMissingGroup`: the second question of §8, whether `H_{2d−1}(Z̃; ℚ) = 0`, and its
  positive answer `questionMissingGroup_true`, from Theorem 17 for `α < 1/d`
  (`theorem_17_hZero`, Garland's method).

Question 29 is `Question29` in `RandomInvolution/Bipartite.lean`. Homology is the reduced simplicial
homology of the face family `ztFaces G` of `Z̃(G)` (`TopComb.SetChain.HZero`), as in `theorem_9_4`.
-/

noncomputable section

namespace RandomInvolution

open TopComb TopComb.RandomGraph

/-- **Conjecture 4.** For `d ≥ 1` and `1/(d + 1) < α < 1/d`, with high probability every continuous
map `f : |Z̃(G)| → ℝ^{2d+1}`, `G ∼ G(n, n^{-α})`, identifies a pair of antipodal points:
`f x = f (ι x)` for some `x`. -/
def Conjecture4 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ α : ℝ, 1 / ((d : ℝ) + 1) < α → α < 1 / (d : ℝ) →
    WHP (pw α) fun _ G => ∀ f : C(Ztilde G, EuclideanSpace ℝ (Fin (2 * d + 1))),
      ∃ x, f x = f (iota G x)

/-- **§8, first question**, read for the homology groups of Theorem 9: for `d ≥ 1` and
`1/(d + 1) < α < 1/d`, with high probability `H̃_k(Z̃(G); ℤ) = 0` for `k ≤ 2d − 2` and for
`k = 2d`. -/
def QuestionIntegerVanishing : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ α : ℝ, 1 / ((d : ℝ) + 1) < α → α < 1 / (d : ℝ) →
    WHP (pw α) fun _ G => (∀ k ≤ 2 * d - 2, SetChain.HZero ℤ (ztFaces G) k) ∧
      SetChain.HZero ℤ (ztFaces G) (2 * d)

/-- **§8, second question**: for `d ≥ 1` and `1/(d + 1) < α < 1/d`, is
`H_{2d−1}(Z̃(G); ℚ) = 0` with high probability? (Whether this can be proved by Garland's method,
the second half of the question, is not a mathematical statement and is not formalized.) -/
def QuestionMissingGroup : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ α : ℝ, 1 / ((d : ℝ) + 1) < α → α < 1 / (d : ℝ) →
    WHP (pw α) fun _ G => SetChain.HZero ℚ (ztFaces G) (2 * d - 1)

/-- **§8, second question, positive answer.** For `d ≥ 1` and `1/(d + 1) < α < 1/d`, with high
probability (indeed with overwhelming probability) `H_{2d−1}(Z̃(G); ℚ) = 0`, by Garland's method
(`theorem_17_hZero`). -/
theorem questionMissingGroup_true : QuestionMissingGroup := by
  intro d hd α hα1 hα
  have hα0 : 0 < α := lt_trans (by positivity) hα1
  exact ((theorem_17_hZero hd hα0 (one_le_dα_lt hd hα)).mono fun _ G h => by
    rw [← zt_eq_ztFaces]
    exact h.2).whp

end RandomInvolution
