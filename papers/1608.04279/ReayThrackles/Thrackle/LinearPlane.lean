module

public import ReayThrackles.Thrackle.PlanarAlgebra

@[expose] public section

/-!
# Three rays in a plane

Among three distinct rays from the origin, the line through one ray strictly separates the
other two. This is the transverse planar argument for the three facets in the proof of
Theorem 5.1 of arXiv:1608.04279.
-/

noncomputable section

namespace ReayThrackles.LinThrackle

/-- The determinant with a fixed vector is a linear functional. -/
def crossLinear (u : PlanarPoint) : PlanarPoint →ₗ[ℝ] ℝ where
  toFun := planeCross u
  map_add' := planeCross_add_right u
  map_smul' t v := by simp

@[simp]
lemma crossLinear_apply (u v : PlanarPoint) : crossLinear u v = planeCross u v := rfl

private lemma neg_smul_of_cross_eq_zero {x y : PlanarPoint} (hx : x ≠ 0) (hy : y ≠ 0)
    (hpos : ∀ t : ℝ, 0 < t → y ≠ t • x) (hcross : planeCross x y = 0) :
    ∃ t : ℝ, t < 0 ∧ y = t • x := by
  obtain ⟨t, ht⟩ := exists_smul_eq_of_planeCross_eq_zero hx hcross
  refine ⟨t, ?_, ht⟩
  rcases lt_trichotomy t 0 with h | h | h
  · exact h
  · exact False.elim (hy (by simp [ht, h]))
  · exact False.elim (hpos t h ht)

private lemma separating_of_cross_eq_zero {x y z : PlanarPoint}
    (hx : x ≠ 0) (hy : y ≠ 0) (hpos : ∀ t : ℝ, 0 < t → y ≠ t • x)
    (hxy : planeCross x y = 0) (hxz : planeCross x z ≠ 0) :
    planeCross z x * planeCross z y < 0 := by
  obtain ⟨t, ht, rfl⟩ := neg_smul_of_cross_eq_zero hx hy hpos hxy
  rw [planeCross_smul_right]
  have hzx : planeCross z x ≠ 0 := by
    rw [planeCross_swap]
    exact neg_ne_zero.mpr hxz
  nlinarith [sq_pos_of_ne_zero hzx]

/-- Three pairwise distinct rays admit a separating line through one of them.
This is the two-dimensional quotient argument in Theorem 5.1 of arXiv:1608.04279. -/
theorem three_rays_separate {x y z : PlanarPoint} (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (hxy : ∀ t : ℝ, 0 < t → y ≠ t • x)
    (hxz : ∀ t : ℝ, 0 < t → z ≠ t • x)
    (hyz : ∀ t : ℝ, 0 < t → z ≠ t • y) :
    planeCross x y * planeCross x z < 0 ∨
      planeCross y x * planeCross y z < 0 ∨
      planeCross z x * planeCross z y < 0 := by
  by_cases hxy0 : planeCross x y = 0
  · by_cases hxz0 : planeCross x z = 0
    · obtain ⟨t, ht, hty⟩ := neg_smul_of_cross_eq_zero hx hy hxy hxy0
      obtain ⟨u, hu, huz⟩ := neg_smul_of_cross_eq_zero hx hz hxz hxz0
      exfalso
      apply hyz (u / t) (div_pos_of_neg_of_neg hu ht)
      rw [hty, smul_smul, div_mul_cancel₀ u ht.ne, huz]
    · exact Or.inr (Or.inr (separating_of_cross_eq_zero hx hy hxy hxy0 hxz0))
  by_cases hxz0 : planeCross x z = 0
  · exact Or.inr (Or.inl (separating_of_cross_eq_zero hx hz hxz hxz0 hxy0))
  by_cases hyz0 : planeCross y z = 0
  · apply Or.inl
    apply separating_of_cross_eq_zero hy hz hyz hyz0
    rw [planeCross_swap]
    exact neg_ne_zero.mpr hxy0
  have hyx : planeCross y x = -planeCross x y := planeCross_swap _ _
  have hzx : planeCross z x = -planeCross x z := planeCross_swap _ _
  have hzy : planeCross z y = -planeCross y z := planeCross_swap _ _
  rw [hyx, hzx, hzy]
  rcases lt_or_gt_of_ne hxy0 with hxy' | hxy' <;>
    rcases lt_or_gt_of_ne hxz0 with hxz' | hxz' <;>
    rcases lt_or_gt_of_ne hyz0 with hyz' | hyz'
  all_goals first
  | exact Or.inl (mul_neg_of_neg_of_pos hxy' hxz')
  | exact Or.inl (mul_neg_of_pos_of_neg hxy' hxz')
  | exact Or.inr (Or.inl (mul_neg_of_pos_of_neg (neg_pos.mpr hxy') hyz'))
  | exact Or.inr (Or.inl (mul_neg_of_neg_of_pos (neg_neg_of_pos hxy') hyz'))
  | exact Or.inr (Or.inr
      (mul_neg_of_pos_of_neg (neg_pos.mpr hxz') (neg_neg_of_pos hyz')))
  | exact Or.inr (Or.inr
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hxz') (neg_pos.mpr hyz')))

end ReayThrackles.LinThrackle
