module

public import TopComb.AlexandrovLimits.Packing

/-!
# Chapter 10, Section 9: packing in balls

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 390 f.: Lemma 10.9.2.

Alexandrov spaces of curvature at least `k` are the spaces with `IsAlexandrov k X`. A set is
`ε`-separated if different points have distance at least `ε`.
-/

@[expose] public section

open Real Set Metric TopComb.AlexandrovSpaces TopComb.AlexandrovLimits
open scoped ENNReal

namespace MetricGeometry

universe u

/-- **Lemma 10.9.2** (p. 390): there is a constant `C` that depends only on `n` and `k` such that,
for every `n`-dimensional Alexandrov space `X` of curvature at least `k`, all points `p`, all `r` in
`(0, 1)` and all `ε` in `(0, 1)`, an `(ε r)`-separated subset of the ball `B_r(p)` is finite and has
at most `C / ε ^ n` points. -/
theorem lemma_10_9_2 (n : ℕ) (k : ℝ) : ∃ C : ℝ, ∀ (X : Type u) [MetricSpace X] [IsAlexandrov k X],
    dimH (univ : Set X) = n → ∀ (p : X) (r ε : ℝ), 0 < r → r < 1 → 0 < ε → ε < 1 →
      ∀ S ⊆ ball p r, (S.Pairwise fun x y => ε * r ≤ dist x y) →
        S.Finite ∧ (S.ncard : ℝ) ≤ C / ε ^ n := by
  refine ⟨(5 * cosh (√(-k) * (5 / 2))) ^ n, fun X _ H hn p r ε hr hr1 hε hε1 S hS hsep => ?_⟩
  obtain ⟨h1, h2⟩ := H.finite_and_ncard_le_of_dimH_le k hn.le hr hε hε1.le
    (hS.trans ball_subset_closedBall) hsep
  refine ⟨h1, h2.trans ?_⟩
  have h3 : cosh (√(-k) * (5 * r / 2)) ≤ cosh (√(-k) * (5 / 2)) := by
    have h4 : 0 ≤ √(-k) * (5 * r / 2) := by positivity
    have h5 : √(-k) * (5 * r / 2) ≤ √(-k) * (5 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg _)
    rw [cosh_le_cosh, abs_of_nonneg h4, abs_of_nonneg (h4.trans h5)]
    exact h5
  gcongr

/-- **Lemma 10.9.2** (p. 390) with an explicit constant, for all radii `r > 0` and for dimension at
most `n`. For `k ≥ 0` the factor `cosh (√(-k) ⬝ 5 r / 2)` is `1`, and the bound is `(5 / ε) ^ n`. -/
theorem lemma_10_9_2_explicit {n : ℕ} (k : ℝ) {X : Type u} [MetricSpace X] [H : IsAlexandrov k X]
    (hn : dimH (univ : Set X) ≤ n) (p : X) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {S : Set X} (hS : S ⊆ closedBall p r) (hsep : S.Pairwise fun x y => ε * r ≤ dist x y) :
    S.Finite ∧ (S.ncard : ℝ) ≤ (5 * cosh (√(-k) * (5 * r / 2))) ^ n / ε ^ n :=
  H.finite_and_ncard_le_of_dimH_le k hn hr hε hε1 hS hsep

end MetricGeometry
