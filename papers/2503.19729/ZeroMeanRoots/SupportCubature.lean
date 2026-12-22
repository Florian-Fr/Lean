module

public import ZeroMeanRoots.IntegrableCubature

/-!
# Odd-degree cubature in the closed support

Theorem 2 of M. Putinar, *A note on Tchakaloff's theorem* (1997), in part:
the hypotheses and the degree of exactness follow by applying the finite-moment formula on
the support. The node bound proved here is `(n+2d).choose (2d)`; it has not been compared
with the node bound printed in the paper.
-/

@[expose] public section

namespace ZeroMeanRoots

open MvPolynomial MeasureTheory Set

variable {n : ℕ}

local notation "Vn" => EuclideanSpace ℝ (Fin n)

/-- All moments up to degree `2d` suffice for a positive formula of degree
`2d−1` on the closed support with at most `(n+2d).choose (2d)` nodes. This node bound is
the one proved here, not necessarily the bound printed by Putinar. -/
theorem putinar_theorem_2 (μ : Measure Vn) [NeZero μ] {d : ℕ} (hd : 1 ≤ d)
    (hi : ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ 2 * d →
      Integrable (fun x : Vn => eval x.ofLp p) μ) :
    ∃ (s : Finset Vn) (w : Vn → ℝ), ↑s ⊆ μ.support ∧ s.Nonempty ∧
      s.card ≤ (n + 2 * d).choose (2 * d) ∧ (∀ x ∈ s, 0 < w x) ∧
      (∑ x ∈ s, w x) = μ.real univ ∧
      ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ 2 * d - 1 →
        ∫ x, eval x.ofLp p ∂μ = ∑ x ∈ s, w x * eval x.ofLp p := by
  have hone : Integrable (fun _ : Vn => (1 : ℝ)) μ := by
    simpa using hi 1 (by simp)
  have : IsFiniteMeasure μ := (integrable_const_iff.mp hone).resolve_left one_ne_zero
  obtain ⟨s, w, hs, hc, hw, hm, he⟩ :=
    integrable_polynomial_cubature μ (A := μ.support) Measure.support_mem_ae (2 * d) hi
  refine ⟨s, w, hs, Finset.nonempty_of_ne_empty ?_, hc, hw, hm, fun p hp => he p ?_⟩
  · intro hem
    rw [hem, Finset.sum_empty] at hm
    exact (measureReal_univ_pos (μ := μ)).ne hm
  · exact (hp.trans_lt (by omega)).le

end ZeroMeanRoots
