module

public import OptimalBrouwer.Approximation
public import OptimalBrouwer.Brouwer
public import OptimalBrouwer.HullProximity

@[expose] public section

/-!
# The optimal approximate Brouwer theorem

A continuous partition-of-unity approximation has a fixed point. Its value
there is a convex combination of image values at nearby points. The sharp
finite convex-hull proximity bound selects one such image value, and the
triangle inequality gives an approximate fixed point of the original map.
-/

noncomputable section

open Set Metric

namespace OptimalBrouwer

/-- The Main Theorem: every ε-continuous self-map of the closed unit ball
has an ε′-fixed point whenever `ε / R n < ε′`. -/
theorem main_theorem {n : ℕ} (hn : 1 ≤ n) {ε ε' : ℝ} (hε : 0 ≤ ε)
    {f : Ball n → Ball n} (hf : IsEpsContinuous ε f) (hε' : ε / R n < ε') :
    ∃ x : Ball n, dist x (f x) ≤ ε' := by
  classical
  obtain ⟨δ, hδ, hdiam⟩ := hf.exists_uniform_ball_image_ediam_le
  let r : ℝ := min δ (ε' - ε / R n)
  have hr : 0 < r := lt_min hδ (sub_pos.mpr hε')
  have hrδ : r ≤ δ := min_le_left _ _
  have hrε : r ≤ ε' - ε / R n := min_le_right _ _
  obtain ⟨F, hF, hlocal⟩ := exists_continuous_ball_approximation f hr
  obtain ⟨y, hy⟩ := exists_fixedPoint_ball n F hF
  have hyhull : (y : EuclideanSpace ℝ (Fin n)) ∈
      convexHull ℝ ((fun z => (f z : EuclideanSpace ℝ (Fin n))) '' Metric.ball y r) := by
    simpa only [hy] using hlocal y
  rw [convexHull_eq_union_convexHull_finite_subsets] at hyhull
  simp only [mem_iUnion] at hyhull
  obtain ⟨s, hs, hys⟩ := hyhull
  have hpair : ∀ a ∈ s, ∀ b ∈ s, dist a b ≤ ε := by
    intro a ha b hb
    obtain ⟨z, hz, rfl⟩ := hs ha
    obtain ⟨w, hw, rfl⟩ := hs hb
    have he : edist (f z) (f w) ≤ ENNReal.ofReal ε :=
      (Metric.edist_le_ediam_of_mem
        (mem_image_of_mem f (Metric.ball_subset_ball hrδ hz))
        (mem_image_of_mem f (Metric.ball_subset_ball hrδ hw))).trans (hdiam y)
    change dist (f z) (f w) ≤ ε
    exact (ENNReal.ofReal_le_ofReal_iff hε).mp (by simpa only [edist_dist] using he)
  obtain ⟨a, ha, hay⟩ := exists_dist_le_of_mem_convexHull hn s hpair hys
  obtain ⟨z, hz, rfl⟩ := hs ha
  refine ⟨z, le_of_lt ?_⟩
  have hfy : dist y (f z) ≤ ε / R n := by
    simpa only [Subtype.dist_eq, dist_comm] using hay
  calc
    dist z (f z) ≤ dist z y + dist y (f z) := dist_triangle _ _ _
    _ ≤ dist z y + ε / R n := add_le_add le_rfl hfy
    _ < r + ε / R n := add_lt_add_of_lt_of_le hz le_rfl
    _ ≤ ε' := by linarith

end OptimalBrouwer
