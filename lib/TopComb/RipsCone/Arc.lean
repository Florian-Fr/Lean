module

public import TopComb.RipsCone.Cone

/-! # Short steps along great circles -/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex Metric TauCeti Real
open TopComb.OperationStability TopComb.Persistence
open scoped Classical RealInnerProductSpace

namespace TopComb.RipsOperations

variable {X : Type} [MetricSpace X] {s t : ℝ} {n : ℕ}

namespace Pole

/-- Coordinate unit vectors. -/
def axis (i : Fin (n + 1)) : Surface n :=
  ⟨EuclideanSpace.single i 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

theorem transverse (hn : 1 ≤ n) : ∃ y : Surface n, ⟪(axis (n := n) 0).val, y.val⟫ = 0 := by
  let j : Fin (n + 1) := ⟨1, by omega⟩
  have hj : (0 : Fin (n + 1)) ≠ j := by intro h; have := congrArg Fin.val h; simp [j] at this
  refine ⟨axis j, ?_⟩
  exact EuclideanSpace.orthonormal_single.2 hj

theorem unit_sphere (v : Ambient n) (h : ⟪v, v⟫ = 1) : v ∈ sphere (0 : Ambient n) 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  exact mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg v])

theorem tangent (o x : Surface n) (ho : ∃ y : Surface n, ⟪o.val, y.val⟫ = 0)
    {d : ℝ} (hd : ⟪o.val, x.val⟫ = cos d) :
    ∃ v : Surface n, ⟪o.val, v.val⟫ = 0 ∧ ⟪x.val, v.val⟫ = sin d := by
  let w := x.val - cos d • o.val
  have hw : ⟪w, w⟫ = sin d ^ 2 := by
    simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm o.val x.val, hd, unit_self]
    nlinarith [sin_sq_add_cos_sq d]
  by_cases hs : sin d = 0
  · obtain ⟨y, hy⟩ := ho
    rw [hs, zero_pow (by decide)] at hw
    have he : x.val = cos d • o.val := sub_eq_zero.mp (inner_self_eq_zero.mp hw)
    exact ⟨y, hy, by rw [he, real_inner_smul_left, hy, mul_zero, hs]⟩
  have hv : ⟪(sin d)⁻¹ • w, (sin d)⁻¹ • w⟫ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, hw]
    field_simp
  refine ⟨⟨_, unit_sphere _ hv⟩, ?_, ?_⟩
  · simp [w, real_inner_smul_right, inner_sub_right, hd]
  simp only [w, real_inner_smul_right, inner_sub_right, unit_self, real_inner_comm o.val x.val, hd]
  rw [show 1 - cos d * cos d = sin d ^ 2 by nlinarith [sin_sq_add_cos_sq d]]
  field_simp

theorem walk (o x : Surface n) (ho : ∃ y : Surface n, ⟪o.val, y.val⟫ = 0)
    {d : ℝ} (hd : d = arccos ⟪o.val, x.val⟫) (a : ℝ) (ha : 0 ≤ a) :
    ∃ y : Surface n, arccos ⟪x.val, y.val⟫ ≤ a ∧
      arccos ⟪y.val, o.val⟫ ≤ max 0 (d - a) := by
  have he : ⟪o.val, x.val⟫ = cos d := by
    rw [hd]
    exact (cos_arccos (abs_le.mp (unit_bound o x)).1 (abs_le.mp (unit_bound o x)).2).symm
  rcases le_total d a with h | h
  · exact ⟨o, by rw [real_inner_comm, ← hd]; exact h,
      by rw [unit_self, arccos_one]; exact le_max_left _ _⟩
  obtain ⟨v, hv, hx⟩ := tangent o x ho he
  let t := d - a
  let z := cos t • o.val + sin t • v.val
  have hz : ⟪z, z⟫ = 1 := by
    simp only [z, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm o.val v.val, hv, unit_self]
    nlinarith [sin_sq_add_cos_sq t]
  have hd' : d ≤ π := hd.trans_le (arccos_le_pi _)
  refine ⟨⟨z, unit_sphere z hz⟩, ?_, ?_⟩
  · have he' : ⟪x.val, z⟫ = cos (d - t) := by
      simp only [z, inner_add_right, real_inner_smul_right, real_inner_comm o.val x.val, he,
        hx, cos_sub]
      ring
    change arccos ⟪x.val, z⟫ ≤ a
    rw [he', show d - t = a by unfold t; ring, arccos_cos ha (h.trans hd')]
  change arccos ⟪z, o.val⟫ ≤ _
  rw [show ⟪z, o.val⟫ = cos t by
    simp [z, inner_add_left, real_inner_smul_left, real_inner_comm o.val v.val, hv],
    arccos_cos (by unfold t; linarith) (by unfold t; linarith)]
  exact le_max_right _ _

end Pole

end TopComb.RipsOperations
