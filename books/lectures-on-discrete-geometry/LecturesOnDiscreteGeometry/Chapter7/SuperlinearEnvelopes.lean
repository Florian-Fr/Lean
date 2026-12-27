module

public import Mathlib.Analysis.Asymptotics.Theta
public import TopComb.DavenportSchinzel.InverseAckermannBound
public import TopComb.LowerEnvelopes.SuperlinearSegments

/-!
# Chapter 7: Lower envelopes of segments with a superlinear number of pieces

J. Matoušek, *Lectures on Discrete Geometry*, Sections 7.2 and 7.3, pp. 169–174. The number `σ(n)`
is `maxSegmentPieces n`, the largest number of pieces of the lower envelope of `n` segments in the
plane. The number `f_k(m)` of the fans is `fanCount k m`.
-/

public section

open Filter Asymptotics TopComb TopComb.DavenportSchinzel TopComb.LowerEnvelopes

namespace LecturesOnDiscreteGeometry

/-- **The construction with fans of segments** (pp. 169–172). For all `k` and `m ≥ 1` and every
number `r` there are `f_k(m)` fans of `m` segments. The segments of a fan have the same left end,
which is on the lower envelope and below all segments of other fans. The slopes are positive, and in
each fan they increase at least by the factor `r`. The word `fanWord k m` is read along the lower
envelope, thus `σ(m f_k(m)) ≥ e_k(m)` for its length `e_k(m)`. -/
theorem page_170_fans_of_segments (k m : ℕ) (hm : 1 ≤ m) :
    (∀ r : ℝ, ∃ S : Fin (fanCount k m) × Fin m → PlaneSegment,
      (∀ F i j, (S (F, i)).left = (S (F, j)).left ∧
        (S (F, i)).eval (S (F, i)).left = (S (F, j)).eval (S (F, j)).left) ∧
      (∀ x y, x.1 ≠ y.1 → (S x).left ∈ (S y).dom →
        (S x).eval (S x).left < (S y).eval (S x).left) ∧
      (∀ x, 0 < (S x).slope) ∧
      (∀ F i j, i < j → r * (S (F, i)).slope ≤ (S (F, j)).slope) ∧
      ∃ w : List (Fin (fanCount k m) × Fin m), IsSegmentEnvelopeWord S w ∧
        w.map (fun x => ((x.1 : ℕ), (x.2 : ℕ))) = (fanWord k m).map FanToken.read) ∧
    (fanWord k m).length ≤ maxSegmentPieces (m * fanCount k m) :=
  ⟨exists_isSegmentEnvelopeWord_fanWord k hm,
    mul_comm m _ ▸ length_fanWord_le_maxSegmentPieces k hm⟩

/-- **Theorem 7.2.1** (p. 169). The number `σ(n)` is superlinear: for every `C` there is `n ≥ 1`
with `σ(n) ≥ C n`. Indeed `σ(n) / n` tends to infinity. Consequently `λ_3(n)` is superlinear,
because `σ(n) ≤ λ_3(n)`. -/
theorem theorem_7_2_1 :
    (∀ C : ℝ, ∃ n : ℕ, 1 ≤ n ∧ C * n ≤ maxSegmentPieces n) ∧
    Tendsto (fun n : ℕ => (maxSegmentPieces n : ℝ) / n) atTop atTop ∧
    (∀ n, maxSegmentPieces n ≤ maxLength 3 n) ∧
    ∀ C : ℝ, ∃ n : ℕ, 1 ≤ n ∧ C * n ≤ maxLength 3 n := by
  have h : ∀ C : ℝ, ∃ n : ℕ, 1 ≤ n ∧ C * n ≤ maxSegmentPieces n := fun C => by
    obtain ⟨n, h1, h2⟩ := ((tendsto_maxSegmentPieces_div.eventually_ge_atTop C).and
      (eventually_ge_atTop 1)).exists
    exact ⟨n, h2, (le_div_iff₀ (by exact_mod_cast h2)).1 h1⟩
  refine ⟨h, tendsto_maxSegmentPieces_div, maxSegmentPieces_le_maxLength, fun C => ?_⟩
  obtain ⟨n, h1, h2⟩ := h C
  exact ⟨n, h1, h2.trans (by exact_mod_cast maxSegmentPieces_le_maxLength n)⟩

/-- **The lower bound with the inverse Ackermann function for segments** (p. 174). For every `n` one
has `σ(n) ≥ n α(n) / 2 - 2 n`. -/
theorem page_174_lower_bound_segments (n : ℕ) :
    (n : ℝ) * inverseAckermann n / 2 - 2 * n ≤ maxSegmentPieces n := by
  have h : (n : ℝ) * inverseAckermann n ≤ 2 * maxSegmentPieces n + 4 * n := by
    exact_mod_cast mul_inverseAckermann_le_maxSegmentPieces n
  linarith

/-- **The order of magnitude of `σ(n)`** (pp. 173–174 and 181): `σ(n) = Θ(n α(n))`. More precisely
`n α(n) / 6 ≤ σ(n) ≤ 70 n α(n)` for every `n`. -/
theorem page_174_order_of_magnitude_segments :
    (fun n : ℕ => (maxSegmentPieces n : ℝ)) =Θ[atTop]
      (fun n : ℕ => (n : ℝ) * inverseAckermann n) ∧
    ∀ n, n * inverseAckermann n ≤ 6 * maxSegmentPieces n ∧
      maxSegmentPieces n ≤ 70 * n * inverseAckermann n := by
  have h : ∀ n, maxSegmentPieces n ≤ 70 * n * inverseAckermann n := fun n =>
    (maxSegmentPieces_le_maxLength n).trans (maxLength_three_le_inverseAckermann n)
  refine ⟨⟨IsBigO.of_bound 70 (Eventually.of_forall fun n => ?_),
    IsBigO.of_bound 6 (Eventually.of_forall fun n => ?_)⟩, fun n =>
    ⟨mul_inverseAckermann_le_six_mul_maxSegmentPieces n, h n⟩⟩
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_assoc]
    exact_mod_cast h n
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast mul_inverseAckermann_le_six_mul_maxSegmentPieces n

end LecturesOnDiscreteGeometry
