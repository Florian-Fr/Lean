module

public import TopComb.GroupTheory.RotationGroup.AxisPosition
public import Mathlib.GroupTheory.Index
public import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Normalizers of axial subgroups of the rotation group

We determine the normalizers in `SO(3)` of the subgroups which preserve the last coordinate axis:

* `normalizer_axisRotations`: the normalizer of `SO(2)` is `O(2)`;
* `normalizer_axisSymmetries`: the group `O(2)` is its own normalizer;
* `normalizer_dihedralRotations`: for `n ≥ 3` the normalizer of the dihedral group of order `2n` is
  the dihedral group of order `4n`;
* `normalizer_cyclicRotations`: for `n ≥ 2` the normalizer of the cyclic group of order `n` is
  `O(2)`;
* `infinite_normalizer_quotient_cyclicRotations`: the cyclic groups have infinite index in their
  normalizers.
-/

@[expose] public section

noncomputable section

open Matrix Real

namespace TopComb.RotationGroup

lemma rotation_mem_axisSymmetries (θ : ℝ) : rotation θ ∈ axisSymmetries :=
  Or.inl (rotation_mulVec_e₃ θ)

lemma axisRotations_le_axisSymmetries : axisRotations ≤ axisSymmetries := fun _ => Or.inl

/-- If a rotation `A` about the last coordinate axis is different from the identity and its
conjugate `g A g⁻¹` is a rotation about the last coordinate axis, then `g` preserves this axis. -/
lemma mem_axisSymmetries_of_conj {A g : SO3} (hA : A ∈ axisRotations) (h1 : A ≠ 1)
    (h : g * A * g⁻¹ ∈ axisRotations) : g ∈ axisSymmetries :=
  eq_or_eq_neg_of_fixed (fun h2 => h1 (conj_eq_one_iff.mp h2)) e₃_ne_zero h (conj_mulVec hA)
    (dotProduct_mulVec_mulVec g _ _)

/-- An element of `O(2)` whose square is not the identity is a rotation about the last coordinate
axis. -/
lemma mem_axisRotations_of_sq_ne_one {A : SO3} (hA : A ∈ axisSymmetries) (h : A * A ≠ 1) :
    A ∈ axisRotations := by
  obtain ⟨θ, rfl | rfl⟩ := mem_axisSymmetries_iff.mp hA
  · exact rotation_mulVec_e₃ θ
  · refine absurd ?_ h
    rw [mul_assoc, ← mul_assoc flip, flip_mul_rotation, mul_assoc _ flip, flip_mul_self, mul_one,
      ← rotation_add, add_neg_cancel, rotation_zero]

/-- A conjugate of a rotation about the last coordinate axis by an element of `O(2)` is the rotation
itself or its inverse. -/
lemma conj_rotation_of_mem_axisSymmetries {g : SO3} (hg : g ∈ axisSymmetries) (θ : ℝ) :
    g * rotation θ * g⁻¹ = rotation θ ∨ g * rotation θ * g⁻¹ = rotation (-θ) := by
  obtain ⟨η, rfl | rfl⟩ := mem_axisSymmetries_iff.mp hg
  · left
    rw [mul_inv_eq_iff_eq_mul, ← rotation_add, ← rotation_add, add_comm]
  · right
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, flip_mul_rotation, ← mul_assoc, ← mul_assoc,
      ← rotation_add, ← rotation_add, add_comm]

lemma le_normalizer_of_conj_mem {K H : Subgroup SO3} (h : ∀ g ∈ K, ∀ A ∈ H, g * A * g⁻¹ ∈ H) :
    K ≤ Subgroup.normalizer (H : Set SO3) := fun g hg => by
  refine Subgroup.mem_normalizer_iff.mpr fun A => ⟨h g hg A, fun hA => ?_⟩
  have h1 := h g⁻¹ (inv_mem hg) _ hA
  simpa only [mul_assoc, inv_mul_cancel_left, inv_inv, inv_mul_cancel, mul_one] using h1

/-- The normalizer in `SO(3)` of the maximal torus `SO(2)` is `O(2)`. -/
theorem normalizer_axisRotations :
    Subgroup.normalizer (axisRotations : Set SO3) = axisSymmetries := by
  refine le_antisymm (fun g hg => ?_) (le_normalizer_of_conj_mem fun g hg A hA => ?_)
  · have h1 : rotation (1 * (2 * π / (2 : ℕ))) ≠ 1 := fun h => by
      have := (rotation_eq_one_iff (m := 2) (by norm_num) 1).mp
        (by rw [Int.cast_one]; exact h)
      norm_num at this
    exact mem_axisSymmetries_of_conj (rotation_mulVec_e₃ _) h1
      ((Subgroup.mem_normalizer_iff.mp hg _).mp (rotation_mulVec_e₃ _))
  · obtain ⟨θ, rfl⟩ := mem_axisRotations_iff.mp hA
    rcases conj_rotation_of_mem_axisSymmetries hg θ with h | h <;> rw [h] <;>
      exact rotation_mulVec_e₃ _

lemma rotation_mul_self_ne_one {n : ℕ} (hn : 3 ≤ n) :
    rotation (2 * π / n) * rotation (2 * π / n) ≠ 1 := fun h => by
  rw [← rotation_add, ← two_mul] at h
  have h1 := (rotation_eq_one_iff (by lia : 0 < n) 2).mp (by exact_mod_cast h)
  have := Int.le_of_dvd two_pos h1
  lia

/-- If `g` normalizes a subgroup of `O(2)` which contains a rotation about the last coordinate axis
whose square is not the identity, then `g` is an element of `O(2)`. -/
lemma mem_axisSymmetries_of_mem_normalizer {H : Subgroup SO3} (hH : H ≤ axisSymmetries) {A : SO3}
    (hA : A ∈ H) (h2 : A * A ≠ 1) {g : SO3} (hg : g ∈ Subgroup.normalizer (H : Set SO3)) :
    g ∈ axisSymmetries := by
  refine mem_axisSymmetries_of_conj (mem_axisRotations_of_sq_ne_one (hH hA) h2)
    (fun h => h2 (by rw [h, one_mul])) (mem_axisRotations_of_sq_ne_one
      (hH ((Subgroup.mem_normalizer_iff.mp hg A).mp hA)) fun h => h2 ?_)
  rw [← conj_eq_one_iff (a := g), ← h]
  simp only [mul_assoc, inv_mul_cancel_left]

/-- The group `O(2)` is its own normalizer in `SO(3)`. -/
theorem normalizer_axisSymmetries :
    Subgroup.normalizer (axisSymmetries : Set SO3) = axisSymmetries :=
  le_antisymm (fun _ hg => mem_axisSymmetries_of_mem_normalizer le_rfl
    (rotation_mem_axisSymmetries _) (rotation_mul_self_ne_one le_rfl) hg) Subgroup.le_normalizer

lemma dihedralRotations_le_axisSymmetries (n : ℕ) : dihedralRotations n ≤ axisSymmetries :=
  fun _ hA => mem_axisSymmetries_iff.mpr ((mem_dihedralRotations.mp hA).imp' _ fun _ => id)

lemma flip_mem_dihedralRotations (n : ℕ) : flip ∈ dihedralRotations n :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

lemma rotation_mem_dihedralRotations (n : ℕ) (k : ℤ) :
    rotation (k * (2 * π / n)) ∈ dihedralRotations n :=
  mem_dihedralRotations.mpr ⟨k, Or.inl rfl⟩

lemma flip_notMem_axisRotations : flip ∉ axisRotations := fun h => by
  have h1 : flip.1 *ᵥ e₃ = e₃ := h
  rw [flip_mulVec_e₃] at h1
  exact e₃_ne_zero (self_eq_neg.mp h1.symm)

lemma rotation_mem_dihedralRotations_iff {n : ℕ} {θ : ℝ} :
    rotation θ ∈ dihedralRotations n ↔ rotation θ ∈ cyclicRotations n := by
  refine ⟨fun h => ?_, fun h => cyclicRotations_le_dihedralRotations n h⟩
  obtain ⟨k, hk | hk⟩ := mem_dihedralRotations.mp h
  · exact mem_cyclicRotations.mpr ⟨k, hk⟩
  · refine absurd (mem_axisRotations_iff.mpr ⟨-(k * (2 * π / n)) + θ, ?_⟩)
      flip_notMem_axisRotations
    rw [rotation_add, hk, rotation_neg, inv_mul_cancel_left]

/-- For `n ≥ 3` the normalizer in `SO(3)` of the dihedral group of order `2n` is the dihedral group
of order `4n`. -/
theorem normalizer_dihedralRotations {n : ℕ} (hn : 3 ≤ n) :
    Subgroup.normalizer (dihedralRotations n : Set SO3) = dihedralRotations (2 * n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by lia : n ≠ 0)
  have hhalf (k : ℤ) : (k : ℝ) * (2 * π / (2 * n : ℕ)) + k * (2 * π / (2 * n : ℕ)) =
      k * (2 * π / n) := by
    push_cast
    field_simp
    ring
  have hconj (θ : ℝ) : rotation θ * flip * (rotation θ)⁻¹ = rotation (θ + θ) * flip := by
    rw [← rotation_neg, mul_assoc, flip_mul_rotation, neg_neg, ← mul_assoc, ← rotation_add]
  refine le_antisymm (fun g hg => ?_) (le_normalizer_of_conj_mem fun g hg A hA => ?_)
  · have key (θ : ℝ) (h : rotation θ ∈ Subgroup.normalizer (dihedralRotations n : Set SO3)) :
        rotation θ ∈ dihedralRotations (2 * n) := by
      have h1 := (Subgroup.mem_normalizer_iff.mp h flip).mp (flip_mem_dihedralRotations n)
      rw [hconj] at h1
      have h2 := mul_mem h1 (flip_mem_dihedralRotations n)
      rw [mul_assoc, flip_mul_self, mul_one, rotation_mem_dihedralRotations_iff] at h2
      obtain ⟨k, hk⟩ := mem_cyclicRotations.mp h2
      obtain ⟨l, hl⟩ := rotation_eq_iff.mp hk
      have h3 : θ = (k + n * l : ℤ) * (2 * π / (2 * n : ℕ)) := by
        push_cast
        field_simp
        field_simp at hl
        linarith
      rw [h3]
      exact rotation_mem_dihedralRotations (2 * n) _
    have hg' := mem_axisSymmetries_of_mem_normalizer (dihedralRotations_le_axisSymmetries n)
      (Subgroup.subset_closure (Set.mem_insert _ _)) (rotation_mul_self_ne_one hn) hg
    obtain ⟨θ, rfl | rfl⟩ := mem_axisSymmetries_iff.mp hg'
    · exact key θ hg
    · have h1 := mul_mem hg (Subgroup.le_normalizer (flip_mem_dihedralRotations n))
      rw [mul_assoc, flip_mul_self, mul_one] at h1
      exact mul_mem (key θ h1) (flip_mem_dihedralRotations _)
  · have h1 (B : SO3) (hB : B ∈ cyclicRotations n) : g * B * g⁻¹ ∈ dihedralRotations n := by
      obtain ⟨k, rfl⟩ := mem_cyclicRotations.mp hB
      rcases conj_rotation_of_mem_axisSymmetries (dihedralRotations_le_axisSymmetries _ hg)
        (k * (2 * π / n)) with h | h <;> rw [h]
      · exact rotation_mem_dihedralRotations n k
      · rw [rotation_neg]
        exact inv_mem (rotation_mem_dihedralRotations n k)
    have h2 : g * flip * g⁻¹ ∈ dihedralRotations n := by
      obtain ⟨k, rfl | rfl⟩ := mem_dihedralRotations.mp hg
      · rw [hconj, hhalf]
        exact mul_mem (rotation_mem_dihedralRotations n k) (flip_mem_dihedralRotations n)
      · have h3 : rotation (k * (2 * π / (2 * n : ℕ))) * flip * flip *
            (rotation (k * (2 * π / (2 * n : ℕ))) * flip)⁻¹ =
            rotation (k * (2 * π / (2 * n : ℕ))) * flip *
              (rotation (k * (2 * π / (2 * n : ℕ))))⁻¹ := by
          rw [_root_.mul_inv_rev, flip_inv, mul_assoc _ flip flip, flip_mul_self, mul_one,
            ← mul_assoc]
        rw [h3, hconj, hhalf]
        exact mul_mem (rotation_mem_dihedralRotations n k) (flip_mem_dihedralRotations n)
    obtain ⟨k, rfl | rfl⟩ := mem_dihedralRotations.mp hA
    · exact h1 _ (mem_cyclicRotations.mpr ⟨k, rfl⟩)
    · have h3 := mul_mem (h1 _ (mem_cyclicRotations.mpr ⟨k, rfl⟩)) h2
      simpa only [mul_assoc, inv_mul_cancel_left] using h3

/-- For `n ≥ 2` the normalizer in `SO(3)` of the cyclic group of order `n` is `O(2)`. -/
theorem normalizer_cyclicRotations {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.normalizer (cyclicRotations n : Set SO3) = axisSymmetries := by
  refine le_antisymm (fun g hg => ?_) (le_normalizer_of_conj_mem fun g hg A hA => ?_)
  · have h1 : rotation (2 * π / n) ≠ 1 := fun h => by
      have h2 := (rotation_eq_one_iff (by lia : 0 < n) 1).mp (by rw [Int.cast_one, one_mul, h])
      have := Int.le_of_dvd one_pos h2
      lia
    exact mem_axisSymmetries_of_conj (rotation_mulVec_e₃ _) h1 (cyclicRotations_le_axisRotations n
      ((Subgroup.mem_normalizer_iff.mp hg _).mp (Subgroup.mem_zpowers _)))
  · obtain ⟨k, rfl⟩ := mem_cyclicRotations.mp hA
    rcases conj_rotation_of_mem_axisSymmetries hg (k * (2 * π / n)) with h | h <;> rw [h]
    · exact hA
    · rw [rotation_neg]
      exact inv_mem hA

/-- The group of rotations about the last coordinate axis is infinite. -/
lemma infinite_axisRotations : Infinite axisRotations := by
  refine Infinite.of_injective (fun n : ℕ => (⟨rotation n, rotation_mulVec_e₃ _⟩ : axisRotations))
    fun m n h => ?_
  obtain ⟨k, hk⟩ := rotation_eq_iff.mp (congrArg Subtype.val h)
  by_cases hk0 : k = 0
  · rw [hk0, Int.cast_zero, mul_zero, add_zero] at hk
    exact_mod_cast hk
  · refine absurd ?_ irrational_pi
    refine ⟨((m : ℚ) - n) / (2 * k), ?_⟩
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    push_cast
    field_simp
    linarith

/-- The finite cyclic subgroups of `SO(3)` have infinite index in their normalizers. -/
theorem infinite_normalizer_quotient_cyclicRotations {n : ℕ} (hn : 0 < n) :
    Infinite (Subgroup.normalizer (cyclicRotations n : Set SO3) ⧸
      (cyclicRotations n).subgroupOf (Subgroup.normalizer (cyclicRotations n : Set SO3))) := by
  let N := Subgroup.normalizer (cyclicRotations n : Set SO3)
  let K := (cyclicRotations n).subgroupOf N
  have hle : axisRotations ≤ N := le_normalizer_of_conj_mem fun g hg A hA => by
    obtain ⟨k, rfl⟩ := mem_cyclicRotations.mp hA
    obtain ⟨θ, rfl⟩ := mem_axisRotations_iff.mp hg
    rw [← rotation_neg, ← rotation_add, ← rotation_add, add_neg_cancel_comm]
    exact hA
  have hN : Infinite N :=
    have := infinite_axisRotations
    Infinite.of_injective _ (Subgroup.inclusion_injective hle)
  have hK : Finite K := by
    have := finite_cyclicRotations hn
    exact Finite.of_injective (fun x : K => (⟨x.1.1, x.2⟩ : cyclicRotations n)) fun x y h => by
      have h1 : x.1.1 = y.1.1 := congrArg (fun z : cyclicRotations n => z.1) h
      exact Subtype.ext (Subtype.ext h1)
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  exact not_finite_iff_infinite.mpr hN
    (Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := K)).symm)

end TopComb.RotationGroup
