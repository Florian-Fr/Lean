module

public import TopComb.GroupTheory.RotationGroup.Normalizers
public import TopComb.GroupTheory.RotationGroup.StandardPositions

/-!
# The group `O(2)` is a maximal subgroup of `SO(3)`

* `eq_top_of_axisRotations_le`: a subgroup of `SO(3)` which contains all rotations about the last
  coordinate axis and an element which does not preserve this axis is the whole group `SO(3)`;
* `axisRotations_le_cases`: consequently a subgroup which contains `SO(2)` is `SO(2)`, `O(2)` or
  `SO(3)`;
* `eq_bot_of_finite_of_normal`: the trivial group is the only finite normal subgroup of `SO(3)`.
-/

@[expose] public section

noncomputable section

open Matrix Real

namespace TopComb.RotationGroup

variable {H : Subgroup SO3}

/-- The last coordinates of the vectors `A e₃` for the elements `A` of a subgroup. -/
def axisHeights (H : Subgroup SO3) : Set ℝ := {c | ∃ A ∈ H, (A.1 *ᵥ e₃) 2 = c}

lemma exists_mulVec_e₃_eq_cyl (A : SO3) :
    ∃ s θ, 0 ≤ s ∧ s ^ 2 + (A.1 *ᵥ e₃) 2 ^ 2 = 1 ∧ A.1 *ᵥ e₃ = cyl s ((A.1 *ᵥ e₃) 2) θ := by
  obtain ⟨s, θ, hs, h⟩ := exists_cyl (A.1 *ᵥ e₃)
  refine ⟨s, θ, hs, ?_, h⟩
  have h1 := (dotProduct_mulVec_mulVec A e₃ e₃).trans e₃_dotProduct_self
  rwa [h, cyl_dotProduct_self] at h1

lemma mem_axisHeights_of_mem_Icc (h : axisRotations ≤ H) {c d : ℝ} (hc : c ∈ axisHeights H)
    (h1 : 2 * c ^ 2 - 1 ≤ d) (h2 : d ≤ 1) : d ∈ axisHeights H := by
  obtain ⟨A, hA, rfl⟩ := hc
  obtain ⟨s, θ, hs, hsc, hcyl⟩ := exists_mulVec_e₃_eq_cyl A
  generalize (A.1 *ᵥ e₃) 2 = c at *
  obtain ⟨t, ht⟩ : ∃ t, s ^ 2 * cos t + c ^ 2 = d := by
    rcases hs.eq_or_lt with rfl | hs0
    · exact ⟨0, by linarith⟩
    · have hs2 := pow_pos hs0 2
      refine ⟨arccos ((d - c ^ 2) / s ^ 2), ?_⟩
      rw [cos_arccos (by rw [le_div_iff₀ hs2]; linarith) (by rw [div_le_iff₀ hs2]; linarith),
        mul_div_cancel₀ _ hs2.ne', sub_add_cancel]
  refine ⟨A⁻¹ * rotation (-t) * A, mul_mem (mul_mem (inv_mem hA) (h (rotation_mulVec_e₃ _))) hA, ?_⟩
  rw [← dotProduct_e₃ (_ *ᵥ _), dotProduct_comm, ← dotProduct_mulVec_mulVec A, ← mul_mulVec,
    mul_assoc, mul_inv_cancel_left, mul_mulVec, hcyl, rotation_mulVec_cyl, cyl_dotProduct]
  rw [show θ - (-t + θ) = t by ring, ht]

/-- **The group `O(2)` is a maximal subgroup of `SO(3)`**: a subgroup which contains the rotations
about the last coordinate axis and an element which does not preserve this axis is `SO(3)`. -/
theorem eq_top_of_axisRotations_le (h : axisRotations ≤ H) {g : SO3} (hg : g ∈ H)
    (hg' : g ∉ axisSymmetries) : H = ⊤ := by
  have h0 : (0 : ℝ) ∈ axisHeights H := by
    by_contra hne
    let r := 1 - (g.1 *ᵥ e₃) 2 ^ 2
    have hr : 0 < r := by
      obtain ⟨s, θ, hs, hsc, hcyl⟩ := exists_mulVec_e₃_eq_cyl g
      have hr' : r = s ^ 2 := by
        change 1 - _ = _
        linarith
      rw [hr']
      refine pow_pos (lt_of_le_of_ne hs fun hs0 => hg' ?_) 2
      rw [← hs0, zero_pow two_ne_zero, zero_add, sq, mul_self_eq_one_iff] at hsc
      have h1 (c : ℝ) : cyl 0 c θ = c • e₃ := by
        ext i
        fin_cases i <;> simp [cyl, e₃]
      rw [← hs0, h1] at hcyl
      rcases hsc with hc | hc <;> rw [hc] at hcyl
      · exact Or.inl (by rw [hcyl, one_smul])
      · exact Or.inr (by rw [hcyl, neg_one_smul])
    have key (k : ℕ) : ∃ c ∈ axisHeights H, 2 ^ k * r ≤ 1 - c ^ 2 := by
      induction k with
      | zero => exact ⟨_, ⟨g, hg, rfl⟩, by rw [pow_zero, one_mul]⟩
      | succ k ih =>
        obtain ⟨c, hc, h1⟩ := ih
        have hpos : 0 < 2 ^ k * r := by positivity
        refine ⟨2 * c ^ 2 - 1, mem_axisHeights_of_mem_Icc h hc le_rfl (by linarith), ?_⟩
        have h2 : 0 < 2 * c ^ 2 - 1 := by
          by_contra h3
          exact hne (mem_axisHeights_of_mem_Icc h hc (by linarith) zero_le_one)
        have h3 : 0 ≤ (2 * c ^ 2 - 1) * (1 - c ^ 2) := mul_nonneg h2.le (by linarith)
        rw [pow_succ]
        nlinarith
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt r⁻¹ (one_lt_two (α := ℝ))
    obtain ⟨c, -, hc⟩ := key k
    rw [inv_lt_iff_one_lt_mul₀ hr] at hk
    nlinarith [sq_nonneg c]
  refine (Subgroup.eq_top_iff' H).mpr fun B => ?_
  obtain ⟨s, θ, hs, hsc, hB⟩ := exists_mulVec_e₃_eq_cyl B
  obtain ⟨A, hA, hAB⟩ : (B.1 *ᵥ e₃) 2 ∈ axisHeights H :=
    mem_axisHeights_of_mem_Icc h h0 (by nlinarith) (by nlinarith [sq_nonneg s])
  obtain ⟨s', θ', hs', hsc', hA'⟩ := exists_mulVec_e₃_eq_cyl A
  rw [hAB] at hsc' hA'
  have hss : s' = s := (sq_eq_sq₀ hs' hs).mp (by linarith)
  have h1 : (rotation (θ - θ') * A).1 *ᵥ e₃ = B.1 *ᵥ e₃ := by
    rw [mul_mulVec, hA', rotation_mulVec_cyl, sub_add_cancel, hss, ← hB]
  have h2 : (rotation (θ - θ') * A)⁻¹ * B ∈ axisRotations := by
    change ((rotation (θ - θ') * A)⁻¹ * B).1 *ᵥ e₃ = e₃
    rw [mul_mulVec, inv_mulVec_eq_iff, h1]
  have h3 := mul_mem (mul_mem (h (rotation_mulVec_e₃ (θ - θ'))) hA) (h h2)
  rwa [mul_inv_cancel_left] at h3

/-- A subgroup of `O(2)` which contains `SO(2)` is `SO(2)` or `O(2)`. -/
theorem eq_of_axisRotations_le_of_le (h : axisRotations ≤ H) (h' : H ≤ axisSymmetries) :
    H = axisRotations ∨ H = axisSymmetries := by
  by_cases h1 : H ≤ axisRotations
  · exact Or.inl (h1.antisymm h)
  · refine Or.inr (h'.antisymm fun B hB => ?_)
    obtain ⟨A, hA, hA'⟩ := IsConcreteLE.not_le_iff_exists.mp h1
    have hA1 := (h' hA).resolve_left hA'
    rcases hB with hB | hB
    · exact h hB
    · have h2 : A⁻¹ * B ∈ axisRotations := by
        change (A⁻¹ * B).1 *ᵥ e₃ = e₃
        rw [mul_mulVec, inv_mulVec_eq_iff, hA1, hB]
      have h3 := mul_mem hA (h h2)
      rwa [mul_inv_cancel_left] at h3

/-- The subgroups of `SO(3)` which contain `SO(2)` are `SO(2)`, `O(2)` and `SO(3)`. -/
theorem axisRotations_le_cases (h : axisRotations ≤ H) :
    H = axisRotations ∨ H = axisSymmetries ∨ H = ⊤ := by
  by_cases h' : H ≤ axisSymmetries
  · exact (eq_of_axisRotations_le_of_le h h').imp_right Or.inl
  · obtain ⟨g, hg, hg'⟩ := IsConcreteLE.not_le_iff_exists.mp h'
    exact Or.inr (Or.inr (eq_top_of_axisRotations_le h hg hg'))

/-- The trivial group is the only finite normal subgroup of `SO(3)`. -/
theorem eq_bot_of_finite_of_normal [Finite H] (hn : H.Normal) : H = ⊥ := by
  by_contra hne
  obtain ⟨⟨A, hA⟩, h1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  have hA1 : A ≠ 1 := fun h => h1 (Subtype.ext h)
  obtain ⟨v, hv, hAv⟩ := exists_unit_fixed A
  have hw : cyl 1 0 0 ⬝ᵥ cyl 1 0 0 = 1 := by
    rw [cyl_dotProduct_self]
    norm_num
  have hpole (w : UnitVector) : ∃ B ∈ H, B ≠ 1 ∧ B • w = w := by
    obtain ⟨g, hg⟩ := exists_mulVec_eq_e₃ hv
    obtain ⟨g', hg'⟩ := exists_mulVec_eq_e₃ w.2
    refine ⟨g'⁻¹ * g * A * (g'⁻¹ * g)⁻¹, hn.conj_mem _ hA _, fun h => hA1 (conj_eq_one_iff.mp h),
      smul_unitVector_eq_iff.mpr ?_⟩
    have h1 : (g'⁻¹ * g).1 *ᵥ v = w.1 := by
      rw [mul_mulVec, hg, inv_mulVec_eq_iff, hg']
    rw [← h1]
    exact conj_mulVec hAv
  let f : axisRotations → Pole H := fun B => ⟨B.1 • ⟨cyl 1 0 0, hw⟩, hpole _⟩
  have hf : Function.Injective f := fun B C h => by
    have h1 : B.1.1 *ᵥ cyl 1 0 0 = C.1.1 *ᵥ cyl 1 0 0 := congrArg (fun w : Pole H => w.1.1) h
    refine Subtype.ext (inv_mul_eq_one.mp (eq_one_of_fixed (A := C.1⁻¹ * B.1) ?_ ?_
      (e₃_cross_cyl_ne_zero one_pos 0))).symm
    · rw [mul_mulVec, inv_mulVec_eq_iff, B.2, C.2]
    · rw [mul_mulVec, inv_mulVec_eq_iff, h1]
  exact (infinite_axisRotations.of_injective f hf).not_finite inferInstance

end TopComb.RotationGroup
