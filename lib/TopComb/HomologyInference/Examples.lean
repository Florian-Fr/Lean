module

public import TopComb.HomologyInference.AlphaComplex
public import TopComb.HomologyInference.CechComplex

/-!
# Samples of a sphere

The sphere of radius `ρ` in `ℝᵈ` has reach at least `ρ` (`hasReachAtLeast_sphere`): every point
other than the centre has a unique nearest point on the sphere. So the theorems on samples of sets
of positive reach apply. For a finite set `S` of points of the unit sphere such that every point of
the sphere has distance at most `2 / 5` from `S`, the union of the open balls of radius `1 / √2`
about the points deformation retracts to the sphere (`deformsOnto_unitSphere`), and the Čech complex
and the alpha complex of `S` at the scale `1 / √2` have the homotopy type of the sphere
(`nonempty_homotopyEquiv_cech_unitSphere`, `nonempty_homotopyEquiv_alpha_unitSphere`).
-/

@[expose] public section

noncomputable section

open Set Metric TopComb.Nerve TopComb.Persistence
open scoped ContinuousMap RealInnerProductSpace

namespace TopComb.HomologyInference

variable {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}

/-- **The reach of a sphere.** The sphere of radius `ρ` in `ℝᵈ` has reach at least `ρ`. -/
theorem hasReachAtLeast_sphere (a : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    HasReachAtLeast (sphere a ρ) ρ := by
  intro y hy
  obtain ⟨q, hq, hyq⟩ := mem_thickening_iff.1 hy
  have hρ : 0 < ρ := dist_nonneg.trans_lt hyq
  have hne : 0 < ‖y - a‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    rintro rfl
    rw [dist_comm, mem_sphere.1 hq] at hyq
    exact hyq.false
  -- the nearest point
  let p := a + (ρ / ‖y - a‖) • (y - a)
  have hpa : p - a = (ρ / ‖y - a‖) • (y - a) := add_sub_cancel_left _ _
  have hp : p ∈ sphere a ρ := by
    rw [mem_sphere_iff_norm, hpa, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg hρ.le,
      div_mul_cancel₀ _ hne.ne']
  have hsq {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ sphere a ρ) :
      dist y x ^ 2 = ‖y - a‖ ^ 2 - 2 * ⟪y - a, x - a⟫ + ρ ^ 2 := by
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right y x a, norm_sub_sq_real,
      mem_sphere_iff_norm.1 hx]
  have hyp : ⟪y - a, p - a⟫ = ρ * ‖y - a‖ := by
    rw [hpa, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨p, ⟨hp, fun x hx => ?_⟩, fun x ⟨hx, hmin⟩ => ?_⟩
  · refine le_of_sq_le_sq ?_ dist_nonneg
    rw [hsq hp, hsq hx, hyp]
    have := real_inner_le_norm (y - a) (x - a)
    rw [mem_sphere_iff_norm.1 hx] at this
    linarith
  · have h1 := pow_le_pow_left₀ dist_nonneg (hmin p hp) 2
    rw [hsq hp, hsq hx, hyp] at h1
    have h2 : ‖x - p‖ ^ 2 = 2 * ρ ^ 2 - 2 * (ρ / ‖y - a‖ * ⟪y - a, x - a⟫) := by
      rw [← sub_sub_sub_cancel_right x p a, norm_sub_sq_real, mem_sphere_iff_norm.1 hx,
        mem_sphere_iff_norm.1 hp, hpa, inner_smul_right, real_inner_comm]
      ring
    have h3 : ρ ^ 2 ≤ ρ / ‖y - a‖ * ⟪y - a, x - a⟫ := by
      calc ρ ^ 2 = ρ / ‖y - a‖ * (ρ * ‖y - a‖) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hρ.le hne.le)
    have h4 : ‖x - p‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by linarith) (sq_nonneg _))
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)

theorem inv_sqrt_two_condition : (1 / √2) ^ 2 + (1 + 2 / 5 - 1 / √2) ^ 2 ≤ (1 - 0 : ℝ) ^ 2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h1 : (1 / √2) = √2 / 2 := by
    rw [div_eq_div_iff (by positivity) two_ne_zero]
    linarith
  have h3 : 1.4142 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [h1]
  nlinarith

/-- **A sample of the unit sphere.** If every point of the unit sphere of `ℝᵈ` has distance at most
`2 / 5` from a point of the set `S` of points of the sphere, then the union of the open balls of
radius `1 / √2` about the points of `S` deformation retracts to the sphere. -/
theorem deformsOnto_unitSphere (hS : S ⊆ sphere 0 1)
    (hdense : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∃ s ∈ S, dist x s ≤ 2 / 5) :
    DeformsOnto (thickening (1 / √2) S) (sphere 0 1) :=
  deformsOnto_thickening_sample (hasReachAtLeast_sphere 0 1) (by positivity) le_rfl zero_le_one
    hdense (fun s hs => ⟨s, hS hs, by simp⟩) inv_sqrt_two_condition

/-- For a finite sample `S` of the unit sphere as in `deformsOnto_unitSphere`, the Čech complex at
the scale `1 / √2`, whose simplices are the sets of points in a common closed ball of this radius,
is homotopy equivalent to the sphere. -/
theorem nonempty_homotopyEquiv_cech_unitSphere (hfin : S.Finite) (hS : S ⊆ sphere 0 1)
    (hdense : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∃ s ∈ S, dist x s ≤ 2 / 5) :
    Nonempty (Poly (ambientCechComplex S univ (1 / √2)) ≃ₕ
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  nonempty_homotopyEquiv_ambientCechComplex_sample (hasReachAtLeast_sphere 0 1) (by positivity)
    ((div_lt_one (by positivity)).2 (Real.lt_sqrt_of_sq_lt (by norm_num))) (by norm_num) le_rfl
    zero_le_one hfin hdense (fun s hs => ⟨s, hS hs, by simp⟩) inv_sqrt_two_condition

/-- For a finite sample `S` of the unit sphere as in `deformsOnto_unitSphere`, the alpha complex at
the scale `1 / √2` is homotopy equivalent to the sphere. -/
theorem nonempty_homotopyEquiv_alpha_unitSphere (hfin : S.Finite) (hS : S ⊆ sphere 0 1)
    (hdense : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∃ s ∈ S, dist x s ≤ 2 / 5) :
    Nonempty (Poly (alphaFiltration (fun s : S => (s : EuclideanSpace ℝ (Fin d))) (1 / √2)) ≃ₕ
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  nonempty_homotopyEquiv_alphaFiltration_sample (hasReachAtLeast_sphere 0 1) (by positivity)
    ((div_lt_one (by positivity)).2 (Real.lt_sqrt_of_sq_lt (by norm_num))) (by norm_num) le_rfl
    zero_le_one hfin hdense (fun s hs => ⟨s, hS hs, by simp⟩) inv_sqrt_two_condition

end TopComb.HomologyInference
