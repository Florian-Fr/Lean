module

public import TopComb.WheelPartitions.Diameters

/-!
# Quartering the disk forces perpendicularity
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace TopComb.WheelPartitions.Cobweb

variable {μ : Measure Plane} {u : Idx → Plane} {b : Idx → ℝ}

/-- Reflection in the line spanned by a normal. -/
def mirror (y : Plane) : Plane ≃ₗᵢ[ℝ] Plane := (ℝ ∙ y).reflection

theorem mirror_fixes (y : Plane) : mirror y y = y :=
  (Submodule.reflection_eq_self_iff y).mpr (Submodule.mem_span_singleton_self _)

theorem mirror_coord (y p : Plane) : ⟪y, mirror y p⟫ = ⟪y, p⟫ := by
  simpa only [mirror_fixes] using (mirror y).inner_map_map y p

theorem mirror_cross (x y p : Plane) : ⟪x, mirror y p⟫ =
    2 * (⟪y, p⟫ / ‖y‖^2) * ⟪x, y⟫ - ⟪x, p⟫ := by
  rw [mirror, Submodule.reflection_singleton_apply, two_smul, inner_sub_right,
    inner_add_right, real_inner_smul_right]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

theorem Quarters.disk_side (h : Quarters uniform u b) (i : Idx) (p : Plane) :
    side u b i p = ⟪u i, p⟫ := by rw [side, h.diameters, sub_zero]

theorem Quarters.disk_sector (h : Quarters uniform u b) (i : Idx) (p : Plane) :
    p ∈ sector u b i ↔ 0 ≤ ⟪u i, p⟫ ∧ 0 ≤ ⟪u (i+1), p⟫ := by
  simp only [sector, mem_ofPred_eq, h.disk_side]

theorem strict_sector_mem {i : Idx} {p : Plane}
    (hp : 0 < side u b i p) (hp' : 0 < side u b (i+1) p) : p ∈ interior (sector u b i) := by
  change p ∈ interior (half u b i ∩ half u b (i+1))
  rw [interior_inter]
  exact ⟨interior_half hp, interior_half hp'⟩

theorem Quarters.disk_acute (h : Quarters uniform u b) (i : Idx) : 0 ≤ ⟪u i, u (i+1)⟫ := by
  by_contra! he
  let f := mirror (u (i+1))
  have hs : sector u b i ⊆ f ⁻¹' sector u b (i+1) := by
    intro p hp
    rw [h.disk_sector] at hp
    change f p ∈ sector u b (i+1)
    rw [h.disk_sector, show i+1+1=i+2 by abel, h.1, inner_neg_left, neg_nonneg]
    refine ⟨(mirror_coord _ _).ge.trans' hp.2, ?_⟩
    rw [show f p = mirror (u (i+1)) p by rfl, mirror_cross]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg zero_le_two (div_nonneg hp.2 (sq_nonneg _))) he.le).trans hp.1)
  have hn := norm_pos_iff.mpr (h.2.2.1 (i+1))
  let t := (2 * ‖u (i+1)‖)⁻¹
  have ht : 0 < t := by unfold t; positivity
  let p := t • u (i+1)
  have hp : p ∈ disk := by
    rw [disk, Metric.mem_ball, dist_zero_right, show p = t • u (i+1) by rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht]
    unfold t
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith
  have hl : ⟪u i, p⟫ < 0 := by
    rw [show p = t • u (i+1) by rfl, real_inner_smul_right]
    exact mul_neg_of_pos_of_neg ht he
  have hr : 0 < ⟪u (i+1), p⟫ := by
    rw [show p = t • u (i+1) by rfl, real_inner_smul_right, real_inner_self_eq_norm_sq]
    positivity
  have hm : p ∈ interior (f ⁻¹' sector u b (i+1)) := by
    apply preimage_interior_subset_interior_preimage f.continuous
    change f p ∈ interior (sector u b (i+1))
    have hfix : f p = p := by unfold p f; rw [map_smul, mirror_fixes]
    rw [hfix]
    apply strict_sector_mem
    · rw [h.disk_side]; exact hr
    · rw [h.disk_side, show i+1+1=i+2 by abel, h.1, inner_neg_left]
      exact neg_pos.mpr hl
  have hd := uniform_strict hs closed_sector hp hm (fun h' =>
    hl.not_ge ((h.disk_sector i p).mp h').1)
  rw [uniform_preserved f closed_sector.measurableSet, h.2.2.2, h.2.2.2] at hd
  exact (lt_irrefl _ hd)

theorem Quarters.perpendicular (h : Quarters uniform u b) (i : Idx) :
    ⟪u i, u (i+1)⟫ = 0 := by
  have he := h.disk_acute (i+1)
  rw [show i+1+1=i+2 by abel, h.1, inner_neg_right, real_inner_comm, neg_nonneg] at he
  exact le_antisymm he (h.disk_acute i)

end TopComb.WheelPartitions.Cobweb
