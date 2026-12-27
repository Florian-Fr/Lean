module

public import TauCeti.Analysis.Normed.Module.CoveringNumber
public import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Seminorms and nets on the sphere

The unit sphere of a normed space of dimension `k` has an `η`-net of at most `(1 + 2 / η)^k` points.
If the values of a seminorm on the points of an `η`-net lie between `c` and `b`, then its values on
the whole sphere lie between `c - η b / (1 - η)` and `b / (1 - η)`.

* `TopComb.exists_finset_net_sphere`: small nets.
* `TopComb.seminorm_le_of_net`, `TopComb.le_seminorm_of_net`: the two bounds.

## References

* T. Figiel, J. Lindenstrauss, V. D. Milman, *The dimension of almost spherical sections of convex
  bodies*, Acta Math. 139 (1977), 53–94.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.4.
-/

public section

open Metric Module

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Nets on the sphere.** For every `η > 0` the unit sphere of a normed space of dimension `k`
contains a set of at most `(1 + 2 / η)^k` points such that every point of the sphere has distance at
most `η` from the set. -/
theorem exists_finset_net_sphere (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {η : ℝ} (hη : 0 < η) :
    ∃ N : Finset E, (∀ y ∈ N, ‖y‖ = 1) ∧ (∀ x : E, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ η) ∧
      (N.card : ℝ) ≤ (1 + 2 / η) ^ finrank ℝ E := by
  lift η to NNReal using hη.le
  obtain ⟨N, hN, hc, hcard⟩ := TauCeti.exists_finset_isCover_sphere (E := E)
    (η := η) (by exact_mod_cast hη.ne')
  refine ⟨N, fun y hy => mem_sphere_zero_iff_norm.1 (hN hy), fun x hx => ?_, hcard⟩
  obtain ⟨y, hy, hxy⟩ := hc (mem_sphere_zero_iff_norm.2 hx)
  refine ⟨y, hy, ?_⟩
  rw [← dist_eq_norm, dist_edist]
  exact ENNReal.toReal_le_coe_of_le_coe hxy

/-- **The upper bound from a net.** If a seminorm is at most `b` on an `η`-net of the unit sphere,
`η < 1`, then it is at most `b / (1 - η)` on the sphere. -/
theorem seminorm_le_of_net (p : Seminorm ℝ E) {N : Finset E} {η b : ℝ} (hη1 : η < 1)
    (hN : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ η) (hb : ∀ y ∈ N, p y ≤ b) {x : E}
    (hx : ‖x‖ = 1) : p x ≤ b / (1 - η) := by
  have hne : (sphere (0 : E) 1).Nonempty := ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
  obtain ⟨z, hz, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn hne
    p.continuous_of_finiteDimensional.continuousOn
  have hz1 := mem_sphere_zero_iff_norm.1 hz
  obtain ⟨y, hy, hzy⟩ := hN z hz1
  -- the norm bound given by the largest value on the sphere
  have h1 : ∀ v : E, p v ≤ ‖v‖ * p z := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h2 : p (‖v‖⁻¹ • v) ≤ p z := isMaxOn_iff.1 hmax _
      (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hv))
    rwa [map_smul_eq_mul, Real.norm_of_nonneg (inv_pos.2 hv').le, inv_mul_le_iff₀ hv'] at h2
  have h2 : p z ≤ b + η * p z := by
    have h3 := map_add_le_add p y (z - y)
    rw [add_sub_cancel] at h3
    exact h3.trans (add_le_add (hb y hy)
      ((h1 _).trans (mul_le_mul_of_nonneg_right hzy (apply_nonneg p z))))
  refine (isMaxOn_iff.1 hmax x (mem_sphere_zero_iff_norm.2 hx)).trans ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **The lower bound from a net.** If the values of a seminorm on an `η`-net of the unit sphere,
`η < 1`, lie between `c` and `b`, then it is at least `c - η b / (1 - η)` on the sphere. -/
theorem le_seminorm_of_net (p : Seminorm ℝ E) {N : Finset E} {η b c : ℝ} (hη1 : η < 1)
    (hN : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ η) (hb : ∀ y ∈ N, p y ≤ b) (hc : ∀ y ∈ N, c ≤ p y)
    {x : E} (hx : ‖x‖ = 1) : c - η * (b / (1 - η)) ≤ p x := by
  obtain ⟨y, hy, hxy⟩ := hN x hx
  have h1 : p (y - x) ≤ η * (b / (1 - η)) := by
    rcases eq_or_ne (y - x) 0 with h0 | h0
    · have h2 : 0 ≤ b := (apply_nonneg p y).trans (hb y hy)
      have h3 : 0 ≤ η := (norm_nonneg _).trans hxy
      rw [h0, map_zero]
      exact mul_nonneg h3 (div_nonneg h2 (by linarith))
    have h2 : 0 < ‖y - x‖ := norm_pos_iff.2 h0
    have h3 := seminorm_le_of_net p hη1 hN hb (norm_smul_inv_norm (𝕜 := ℝ) h0)
    have h4 : (0 : ℝ) ≤ b / (1 - η) := (apply_nonneg p _).trans h3
    rw [map_smul_eq_mul] at h3
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h3
    rw [Real.norm_of_nonneg (inv_pos.2 h2).le, inv_mul_le_iff₀ h2] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ h4)
    rwa [norm_sub_rev]
  have h2 := map_add_le_add p x (y - x)
  rw [add_sub_cancel] at h2
  linarith [hc y hy]

end TopComb
