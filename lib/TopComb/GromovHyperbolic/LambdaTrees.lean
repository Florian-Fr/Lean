module

public import TopComb.GromovHyperbolic.RealTrees
public import TauCeti.GroupTheory.LambdaTree.GromovProduct
public import TauCeti.GroupTheory.LambdaTree.ZeroHyperbolic

/-!
# Real trees as `Λ`-trees for `Λ = ℝ`

For a linearly ordered abelian group `Λ`, a `Λ`-tree is a set with a distance with values in `Λ`
such that any two points are joined by a segment, and segments satisfy two conditions on unions and
intersections (`TauCeti.LambdaMetric.IsTree`). For `Λ = ℝ` these are the nonempty real trees, that
is, the geodesic `0`-hyperbolic metric spaces (`isTree_lambdaMetric_iff`).
-/

@[expose] public section

open Set Metric TauCeti

namespace TopComb.GromovHyperbolic

variable (X : Type*) [MetricSpace X]

/-- The distance of a metric space as a metric with values in the ordered group `ℝ`. -/
noncomputable def lambdaMetric : LambdaMetric ℝ X where
  toFun := dist
  refl' := dist_self
  symm' := dist_comm
  triangle' := dist_triangle
  eq_of_eq_zero' := eq_of_dist_eq_zero

variable {X}

@[simp]
theorem lambdaMetric_apply (x y : X) : lambdaMetric X x y = dist x y := rfl

theorem isSegment_lambdaMetric_iff {S : Set X} {x y : X} :
    (lambdaMetric X).IsSegment S x y ↔ IsSegment S x y := by
  refine ⟨fun h ↦ isSegment_iff.2 ⟨fun p hp q hq ↦ h.dist_eq_abs_sub hp hq, fun p hp ↦ ?_,
    h.left_mem, h.right_mem, fun r hr ↦ h.exists_dist_eq h.left_mem h.right_mem hr.1 hr.2⟩,
    fun h ↦ ?_⟩
  · have := h.dist_add_dist hp
    simp only [lambdaMetric_apply] at this
    linarith [dist_nonneg (x := p) (y := y)]
  · obtain ⟨γ, hγ, rfl⟩ := h
    refine LambdaMetric.isSegment_iff.2 ⟨fun t ↦ γ (t / dist x y), by simp [hγ.source], ?_,
      ((lambdaMetric X).isometricOn_iff).2 hγ.isShortestOn, ?_⟩
    · rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h | h
      · simp only [lambdaMetric_apply, ← h, div_zero, hγ.source]
        exact dist_eq_zero.1 h.symm
      · simp only [lambdaMetric_apply, div_self h.ne', hγ.target]
    · rw [lambdaMetric_apply]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨_, ⟨div_nonneg ht.1 dist_nonneg, div_le_one_of_le₀ ht.2 dist_nonneg⟩, rfl⟩
      · rintro _ ⟨t, ht, rfl⟩
        refine ⟨t * dist x y, ⟨mul_nonneg ht.1 dist_nonneg,
          mul_le_of_le_one_left dist_nonneg ht.2⟩, ?_⟩
        rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h | h
        · have := hγ.dist_eq 0 (left_mem_Icc.2 zero_le_one) t ht
          rw [← h, mul_zero, dist_eq_zero] at this
          simpa [← h] using this
        · simp only [mul_div_cancel_right₀ _ h.ne']

variable (X) in
/-- **The nonempty real trees are the `Λ`-trees for `Λ = ℝ`.** -/
theorem isTree_lambdaMetric_iff : (lambdaMetric X).IsTree ↔ Nonempty X ∧ IsRealTree X := by
  constructor
  · intro h
    refine ⟨h.nonempty, ⟨⟨fun x y ↦ ?_⟩, le_rfl, fun w x y z ↦ ?_⟩⟩
    · obtain ⟨S, hS⟩ := LambdaMetric.isGeodesic_iff.1 h.isGeodesic x y
      obtain ⟨γ, hγ, -⟩ := isSegment_lambdaMetric_iff.1 hS
      exact ⟨γ, hγ⟩
    · have := h.min_dist_add_dist_sub_dist_le w x y z
      simp only [lambdaMetric_apply] at this
      simp only [gromovProduct_eq, sub_zero]
      rcases min_le_iff.1 this with h' | h'
      · exact min_le_iff.2 (Or.inl (by linarith))
      · exact min_le_iff.2 (Or.inr (by linarith))
  · rintro ⟨⟨v⟩, h⟩
    have := h.isGeodesicSpace
    refine LambdaMetric.IsGeodesic.isTree
      (LambdaMetric.isGeodesic_iff.2 fun x y ↦ ?_) v (fun x y ↦ ⟨_, (add_halves _).symm⟩)
      fun x y z ↦ ?_
    · obtain ⟨S, hS⟩ := exists_isSegment x y
      exact ⟨S, isSegment_lambdaMetric_iff.2 hS⟩
    · have := h.isGromovHyperbolicWith.le_gromovProduct v x y z
      simp only [gromovProduct_eq, sub_zero] at this
      simp only [lambdaMetric_apply]
      rcases min_le_iff.1 this with h' | h'
      · exact min_le_iff.2 (Or.inl (by linarith))
      · exact min_le_iff.2 (Or.inr (by linarith))

end TopComb.GromovHyperbolic
