module

public import TopComb.BallDistance.Basic
public import TopComb.Discontinuity.DubinsSchwarz

/-! # Distortion on the boundary sphere

For Theorem 2 of arXiv:2609.09652, approximate a function on the
sphere by a continuous selection from the convex hulls of values on
small neighborhoods. The common value at antipodes gives a pair of
nearby images, while the original distance approaches two.
-/

@[expose] public section
noncomputable section
namespace TopComb.BallDistance

open Metric Set GromovHausdorff MetricConvergence Examples TopComb.Convex

theorem chord_bound {m n : ℕ} (hn : n ≤ m) (f : Sphere m → Space n) {D : ℝ}
    (hf : ∀ x y, |dist (f x) (f y) - dist x y| ≤ D) :
    2 ≤ D * (1 + alpha n) := by
  rw [alpha_eq]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε := δ / 4
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨g,hg⟩ := exists_continuous_mem_convexHull_ball f he
  have hd : Module.finrank ℝ (Space n) ≤ n := finrank_euclideanSpace_fin.le
  obtain ⟨x,hx⟩ := BorsukUlam.exists_antipodal_eq_finrank (hd.trans hn) g.continuous
  have hdiam (z : Sphere m) :
      ∀ a ∈ f '' ball z ε, ∀ b ∈ f '' ball z ε, dist a b ≤ D + 2 * ε := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨w,hw,rfl⟩
    linarith [(abs_le.mp (hf y w)).2,dist_triangle_right y w z,mem_ball.mp hy,mem_ball.mp hw]
  have hi : (convexHull ℝ (f '' ball x ε) ∩ convexHull ℝ (f '' ball (-x) ε)).Nonempty :=
    ⟨g x,hg x,by rw [hx]; exact hg _⟩
  obtain ⟨_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,h⟩ :=
    exists_dist_le_of_convexHull_inter hd (hdiam x) (hdiam (-x)) hi
  have h₂ : 2 ≤ dist y z + 2 * ε := by
    linarith [opposite x,dist_triangle4 x y z (-x),mem_ball'.mp hy,mem_ball.mp hz]
  have h₃ := mul_le_mul_of_nonneg_left (meetingRatio_lt_one n).le he.le
  have h₄ : 4 * ε = δ := by unfold ε; ring
  linarith [(abs_le.mp (hf y z)).1]

/-- Theorem 2 of arXiv:2609.09652, with the parity formulas in `alpha_formula`. -/
theorem lower {m n : ℕ} (hm : n < m) :
    1 / (1 + alpha n) ≤ ghDist (Ball m) (Ball n) := by
  cases m with
  | zero => omega
  | succ m =>
    by_contra! h
    have hc : correspondenceEGHDist (Ball (m+1)) (Ball n) <
        ENNReal.ofReal (1 / (1 + alpha n)) := by
      rw [correspondenceEGHDist_eq_ofReal_ghDist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [bound_half n])).mpr h
    obtain ⟨D,hD,_,f,hf⟩ := exists_isApproxIsometry_lt_of_correspondenceEGHDist_lt hc
    have hb := chord_bound (Nat.le_of_lt_succ hm) (fun x => (f (boundary x)).val)
      (D := D) (fun x y => hf.abs_dist_sub_le (boundary x) (boundary y))
    rw [← mul_div_assoc,mul_one,lt_div_iff₀ (by linarith [alpha_nonneg n])] at hD
    exact hD.not_ge hb

/-- The strict half bound in the abstract of arXiv:2609.09652. -/
theorem half_lt {m n : ℕ} (hm : n < m) :
    (1 : ℝ) / 2 < ghDist (Ball m) (Ball n) :=
  (bound_half n).trans_le (lower hm)

/-- Proposition 1 of arXiv:2609.09652. -/
theorem eighth_le {m n : ℕ} (hm : n < m) :
    (1 : ℝ) / 8 ≤ ghDist (Ball m) (Ball n) := by linarith [half_lt hm]

end TopComb.BallDistance
