module

public import TopComb.HyperbolicPlane.LengthMetric
public import TopComb.HyperbolicPlane.Lines

/-!
# The lines of the disc that correspond to vertical rays

The inversion with centre `-i` and radius `√2` maps the upper half-plane to the unit disc. The
images of the vertical rays are the lines of the disc whose closure in the plane contains the point
`-i` of the boundary circle.

## Main results

* `norm_discCoe_inversion_add_I_mul`: the distance of the image of `z` to `-i` is `2 / |z + i|`.
* `neg_I_mem_closure_image_iff`: the characterization of the images of the vertical rays.
* `dist_eq_abs_log_sub_log`: the distance of two points on a vertical ray.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Exercise 5.3.2.
-/

@[expose] public section

open Set TauCeti TauCeti.UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups

noncomputable section

namespace TopComb.HyperbolicPlane

/-- The inversion multiplies the distances to its centre `-i` to the square `2` of its radius. -/
theorem norm_discCoe_inversion_add_I_mul (z : ℍ) :
    ‖discCoe (inversionIsometryEquiv z) + Complex.I‖ * ‖(z : ℂ) + Complex.I‖ = 2 := by
  have hz : (z : ℂ) ≠ -Complex.I := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith [z.im_pos]
  have hz' : (z : ℂ) + Complex.I ≠ 0 := fun h ↦ hz (eq_neg_of_add_eq_zero_left h)
  have h1 := EuclideanGeometry.dist_inversion_center (-Complex.I) (z : ℂ) √2
  rw [discCoe_inversionIsometryEquiv, ← sub_neg_eq_add, ← dist_eq_norm, h1, ← sub_neg_eq_add,
    ← dist_eq_norm, Real.sq_sqrt two_pos.le]
  exact div_mul_cancel₀ _ (dist_ne_zero.2 hz)

/-- **The lines of the disc that correspond to vertical rays.** The image of a line of the upper
half-plane in the disc has the point `-i` of the boundary circle in its closure if and only if the
line is a vertical ray. -/
theorem neg_I_mem_closure_image_iff (g : PSL(2, ℝ)) :
    -Complex.I ∈ closure ((discCoe ∘ inversionIsometryEquiv) '' range (geodesicLine g)) ↔
      ∃ a : ℝ, range (geodesicLine g) = {z : ℍ | z.re = a} := by
  constructor
  · intro h
    rcases range_geodesicLine_eq_vertical_or_circle g with h1 | ⟨a, R, hR, h1⟩
    · exact h1
    · exfalso
      have hpos : 0 < R + |a| + 1 := by positivity
      obtain ⟨_, ⟨z, hz, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 h (2 / (R + |a| + 1)) (by positivity)
      rw [h1] at hz
      have h2 : ‖(z : ℂ) + Complex.I‖ ≤ R + |a| + 1 := by
        calc ‖(z : ℂ) + Complex.I‖ = ‖((z : ℂ) - a) + a + Complex.I‖ := by ring_nf
          _ ≤ ‖(z : ℂ) - a‖ + ‖(a : ℂ)‖ + ‖Complex.I‖ := norm_add₃_le
          _ = R + |a| + 1 := by
            rw [← dist_eq_norm, hz, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
      have h3 := norm_discCoe_inversion_add_I_mul z
      rw [dist_comm, dist_eq_norm, sub_neg_eq_add, Function.comp_apply, lt_div_iff₀ hpos] at hd
      nlinarith [norm_nonneg (discCoe (inversionIsometryEquiv z) + Complex.I)]
  · rintro ⟨a, ha⟩
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    let z : ℍ := ⟨⟨a, 2 / ε⟩, by positivity⟩
    refine ⟨_, ⟨z, by rw [ha]; rfl, rfl⟩, ?_⟩
    have h3 := norm_discCoe_inversion_add_I_mul z
    have h4 : 2 / ε < ‖(z : ℂ) + Complex.I‖ := by
      refine lt_of_lt_of_le ?_ (Complex.im_le_norm _)
      simp [z]
    rw [dist_comm, dist_eq_norm, sub_neg_eq_add, Function.comp_apply]
    have h5 : 0 < 2 / ε := by positivity
    by_contra h6
    rw [not_lt] at h6
    have h7 : ε * (2 / ε) = 2 := by field_simp
    nlinarith

/-- The distance of two points on a vertical ray is `|ln y₁ - ln y₂|`. -/
theorem dist_eq_abs_log_sub_log {z w : ℍ} (h : z.re = w.re) :
    dist z w = |Real.log z.im - Real.log w.im| := by
  rw [UpperHalfPlane.dist_of_re_eq h, Real.dist_eq]

end TopComb.HyperbolicPlane
