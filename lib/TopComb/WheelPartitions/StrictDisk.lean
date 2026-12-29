module

public import TopComb.WheelPartitions.Perpendicular

/-!
# Strict increase of triangle mass before saturation
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace TopComb.WheelPartitions.Cobweb

variable {μ : Measure Plane} {u : Idx → Plane} {b : Idx → ℝ}

variable {r s : Four} {i : Idx}

theorem ae_in_disk : ∀ᵐ p ∂uniform, p ∈ disk := by
  have he := ae_iff.mp (ae_restrict_mem (μ := (volume : Measure Plane))
    disk_open.measurableSet)
  rw [ae_iff, uniform, smul_apply, he, smul_zero]

theorem Quarters.disk_gap (h : Quarters uniform u b) (hr : ∀ i, 0 < r i)
    (hm : masses uniform u b r i < 1/4) :
    ∃ p ∈ disk, 0 < side u b i p ∧ 0 < side u b (i+1) p ∧ 1 < gauge u b r i p := by
  by_contra! he
  have hs : sector u b i ≤ᵐ[uniform] triangle u b r i := by
    filter_upwards [ae_in_disk, h.ae_side uniform_ac i, h.ae_side uniform_ac (i+1)]
      with p hp h₁ h₂
    intro hx
    exact ⟨hx, hr _, hr _, he p hp (hx.1.lt_of_ne h₁.symm) (hx.2.lt_of_ne h₂.symm)⟩
  have hl : uniform.real (sector u b i) ≤ masses uniform u b r i :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)
  rw [h.2.2.2] at hl
  exact hm.not_ge hl

theorem Quarters.scale_side (h : Quarters uniform u b) (i : Idx) (t : ℝ) (p : Plane) :
    side u b i (t • p) = t * side u b i p := by
  rw [h.disk_side, h.disk_side, real_inner_smul_right]

theorem Quarters.scale_gauge (h : Quarters uniform u b) (i : Idx) (t : ℝ) (p : Plane) :
    gauge u b r i (t • p) = t * gauge u b r i p := by
  rw [gauge, gauge, h.scale_side, h.scale_side, mul_add, mul_div_assoc, mul_div_assoc]

theorem interior_triangle (hr : ∀ i, 0 < r i) {p : Plane}
    (hp : 0 < side u b i p) (hp' : 0 < side u b (i+1) p)
    (hg : gauge u b r i p < 1) : p ∈ interior (triangle u b r i) := by
  have ho : IsOpen {q | gauge u b r i q < 1} := isOpen_lt continuous_gauge continuous_const
  have hsub : sector u b i ∩ {q | gauge u b r i q < 1} ⊆ triangle u b r i :=
    fun q hq => ⟨hq.1, hr _, hr _, (show gauge u b r i q < 1 from hq.2).le⟩
  apply interior_mono hsub
  rw [interior_inter, ho.interior_eq]
  exact ⟨strict_sector_mem hp hp', hg⟩

theorem Quarters.disk_strict (h : Quarters uniform u b) (hr : ∀ i, 0 < r i)
    (hs : ∀ i, 0 < s i) (hi : r i < s i) (hj : r (i+1) = s (i+1))
    (hm : masses uniform u b r i < 1/4) :
    masses uniform u b r i < masses uniform u b s i := by
  obtain ⟨p, hp, hx, hy, hg⟩ := h.disk_gap hr hm
  have hl : gauge u b s i p < gauge u b r i p := by
    rw [gauge, gauge, hj]
    exact add_lt_add_left (div_lt_div_of_pos_left hx (hr i) hi) _
  obtain ⟨a, ha, ha'⟩ := exists_between (max_lt hg hl)
  have h1 : 1 < a := (le_max_left _ _).trans_lt ha
  have h2 : gauge u b s i p < a := (le_max_right _ _).trans_lt ha
  have h0 : 0 < a := zero_lt_one.trans h1
  have hd : a⁻¹ • p ∈ disk := by
    rw [disk, Metric.mem_ball, dist_zero_right] at hp ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h0), inv_mul_lt_iff₀ h0, mul_one]
    exact hp.trans h1
  have hn : a⁻¹ • p ∉ triangle u b r i := by
    intro hp'
    have he := hp'.2.2.2
    rw [h.scale_gauge, inv_mul_le_iff₀ h0, mul_one] at he
    exact ha'.not_ge he
  have ht : a⁻¹ • p ∈ interior (triangle u b s i) := by
    apply interior_triangle hs
    · rw [h.scale_side]; exact mul_pos (inv_pos.mpr h0) hx
    · rw [h.scale_side]; exact mul_pos (inv_pos.mpr h0) hy
    · rw [h.scale_gauge, inv_mul_lt_iff₀ h0, mul_one]; exact h2
  apply uniform_strict _ closed_triangle hd ht hn
  rintro q ⟨hq, _, _, hq'⟩
  refine ⟨hq, hs _, hs _, le_trans ?_ hq'⟩
  rw [gauge, gauge, hj]
  exact add_le_add_left (div_le_div_of_nonneg_left hq.1 (hr i) hi.le) _

end TopComb.WheelPartitions.Cobweb
