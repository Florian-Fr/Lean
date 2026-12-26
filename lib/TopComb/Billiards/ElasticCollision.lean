module

public import TopComb.Billiards.HardBalls

/-!
# The conservation laws for the collision of two balls

`TopComb.Billiards.IsElasticCollision` is the explicit formula for the velocities of two balls after
an elastic collision. By `isElasticCollision_iff` it is equivalent to the laws of mechanics:
momentum and energy are conserved, and the force has the direction of the line through the centers.
`IsElasticCollision.smul` is the behaviour under a change of the units of length and time.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace TopComb.Billiards

variable {ι : Type*} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m r : ι → ℝ} {a v v' : ι → V} {i j : ι}

/-- **Elastic collision by the conservation laws.** The balls `i` and `j` touch each other and
approach each other. The velocities change such that the total momentum and the total energy of the
two balls are preserved, and the change of the velocity of the ball `i` has the direction of the
line through the centers. The other balls keep their velocities. -/
theorem isElasticCollision_iff (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i) :
    IsElasticCollision m r i j a v v' ↔ dist (a i) (a j) = r i + r j ∧
      ⟪v i - v j, a i - a j⟫ < 0 ∧ v i ≠ v' i ∧
      m i • v i + m j • v j = m i • v' i + m j • v' j ∧
      m i * ‖v i‖ ^ 2 + m j * ‖v j‖ ^ 2 = m i * ‖v' i‖ ^ 2 + m j * ‖v' j‖ ^ 2 ∧
      (∃ α : ℝ, v' i - v i = α • (a i - a j)) ∧ ∀ k, k ≠ i → k ≠ j → v' k = v k := by
  have hmi := hm i
  have hmj := hm j
  have hS : 0 < r i + r j := add_pos (hr i) (hr j)
  -- the energy for a change of the velocities in the direction of the centers
  have energy (α : ℝ) (hd : dist (a i) (a j) = r i + r j) :
      m i * ‖v i + α • (a i - a j)‖ ^ 2 + m j * ‖v j - (m i / m j * α) • (a i - a j)‖ ^ 2 -
        (m i * ‖v i‖ ^ 2 + m j * ‖v j‖ ^ 2) = m i * α *
        (2 * ⟪v i - v j, a i - a j⟫ + α * (r i + r j) ^ 2 * ((m i + m j) / m j)) := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
      ← dist_eq_norm (a i), hd, inner_smul_right, inner_smul_right, inner_sub_left,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    field_simp
    ring
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    set α := -(2 * m j / (m i + m j) * (⟪v i - v j, a i - a j⟫ / (r i + r j) ^ 2)) with hα
    have hα0 : 0 < α := by
      rw [hα, neg_pos]
      exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos h2 (by positivity))
    have e1 : v' i = v i + α • (a i - a j) := by rw [h3, hα]; module
    have e2 : v' j = v j - (m i / m j * α) • (a i - a j) := by
      rw [h4, hα, sub_eq_add_neg (v j), ← neg_smul]
      congr 2
      field_simp
    have hne : a i - a j ≠ 0 := by
      rw [← norm_pos_iff, ← dist_eq_norm, h1]
      exact hS
    refine ⟨h1, h2, ?_, ?_, ?_, ⟨α, by rw [e1, add_sub_cancel_left]⟩, h5⟩
    · rw [e1, ne_eq, eq_comm, add_eq_left]
      exact smul_ne_zero hα0.ne' hne
    · rw [e1, e2]
      clear_value α
      generalize a i - a j = e
      rw [smul_add, smul_sub, smul_smul, smul_smul]
      have : m j * (m i / m j * α) = m i * α := by field_simp
      rw [this]
      abel
    · rw [e1, e2, eq_comm, ← sub_eq_zero, energy α h1]
      have : 2 * ⟪v i - v j, a i - a j⟫ + α * (r i + r j) ^ 2 * ((m i + m j) / m j) = 0 := by
        rw [hα]
        field_simp
        ring
      rw [this, mul_zero]
  · rintro ⟨h1, h2, h3, h4, h5, ⟨α, h6⟩, h7⟩
    have e1 : v' i = v i + α • (a i - a j) := by rw [← h6]; abel
    have hα0 : α ≠ 0 := by
      rintro rfl
      exact h3 (by simp [e1])
    have e2 : v' j = v j - (m i / m j * α) • (a i - a j) := by
      refine smul_right_injective V hmj.ne' ?_
      have : m j * (m i / m j * α) = m i * α := by field_simp
      dsimp only
      rw [smul_sub, smul_smul, this]
      rw [e1, smul_add, smul_smul, add_assoc, add_right_inj] at h4
      rw [h4]
      abel
    rw [e1, e2, eq_comm, ← sub_eq_zero, energy α h1] at h5
    have h8 := (mul_eq_zero.1 h5).resolve_left (mul_ne_zero hmi.ne' hα0)
    have h9 : α = -(2 * m j / (m i + m j) * (⟪v i - v j, a i - a j⟫ / (r i + r j) ^ 2)) := by
      field_simp at h8 ⊢
      linarith
    refine ⟨h1, h2, ?_, ?_, h7⟩
    · rw [e1, h9]
      module
    · rw [e2, h9, sub_eq_add_neg (v j), ← neg_smul]
      congr 2
      field_simp

/-- Elastic collisions in other units of length and time. -/
theorem IsElasticCollision.smul (h : IsElasticCollision m r i j a v v') {c l : ℝ} (hc : 0 < c)
    (hl : 0 < l) : IsElasticCollision m (fun k ↦ c * r k) i j (fun k ↦ c • a k) (fun k ↦ l • v k)
      (fun k ↦ l • v' k) := by
  have e1 : l • v i - l • v j = l • (v i - v j) := (smul_sub _ _ _).symm
  have e2 : c • a i - c • a j = c • (a i - a j) := (smul_sub _ _ _).symm
  have e3 : ⟪l • (v i - v j), c • (a i - a j)⟫ = l * c * ⟪v i - v j, a i - a j⟫ := by
    rw [real_inner_smul_left, inner_smul_right, mul_assoc]
  have e4 (β : ℝ) : β * (l * c * ⟪v i - v j, a i - a j⟫ / (c * r i + c * r j) ^ 2) * c =
      l * (β * (⟪v i - v j, a i - a j⟫ / (r i + r j) ^ 2)) := by
    rw [← mul_add, mul_pow]
    field_simp
  refine ⟨?_, ?_, ?_, ?_, fun k h1 h2 ↦ by rw [h.other_eq k h1 h2]⟩
  · rw [dist_smul₀, h.dist_eq, Real.norm_of_nonneg hc.le, mul_add]
  · rw [e1, e2, e3]
    exact mul_neg_of_pos_of_neg (mul_pos hl hc) h.approach
  · rw [e1, e2, e3, smul_smul, e4, h.left_eq, smul_sub, smul_smul]
  · rw [e1, e2, e3, smul_smul, e4, h.right_eq, smul_add, smul_smul]

end TopComb.Billiards
