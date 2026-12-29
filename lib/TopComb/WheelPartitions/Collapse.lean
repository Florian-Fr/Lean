module

public import TopComb.WheelPartitions.Scale

/-!
# Degenerations at the faces of the parameter simplex

The outer cone of a shrinking lower side intersects the support box only
within radial distance R. Its limit in the box is contained in a single
line. The closing side instead moves above the entire box.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace TopComb.WheelPartitions

variable {m : ℕ} {x : Label m → ℝ} {R : ℝ} {p : Plane}

theorem center_avoids (hm : 2 ≤ m) (hR : 0 < R) (hx : x none = 0) (hp : p 0 ≠ 0) :
    ∀ᶠ y in 𝓝[positive (Label m)] x, p ∉ (shape R y).cell none := by
  have hd : Tendsto (fun y : Label m → ℝ => y none) (𝓝[positive (Label m)] x) (𝓝 0) := by
    rw [← hx]
    exact (continuous_apply _).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, hd.eventually (gt_mem_nhds (abs_pos.mpr hp)),
    hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/3))] with y hy ha hb
  intro hmem
  have hr : (shape R y).r = y none := by
    have hv : y none < 1/3 := hb
    simp only [shape, max_eq_left (show 3*y none-1 ≤ 0 by linarith), zero_mul, add_zero]
  have hv := shape_valid hm hR hy
  have hw := mul_le_of_le_one_right hv.pos.le (shape_width_le (R := R) hy)
  obtain ⟨h₁, h₂⟩ := hv.horiz (Frame.central_iff.mp hmem)
  rw [mul_neg] at h₁
  exact (show y none < |p 0| from ha).not_ge
    ((abs_le.mpr ⟨h₁,h₂⟩).trans (hw.trans_eq hr))

theorem closing_avoids (hm : 2 ≤ m) (hR : 0 < R) (hx : x (some none) = 0) (hp : Box R p) :
    ∀ᶠ y in 𝓝[positive (Label m)] x, p ∉ (shape R y).cell (some none) := by
  have hd : Tendsto (fun y : Label m → ℝ => y (some none)) (𝓝[positive (Label m)] x)
      (𝓝 0) := by
    rw [← hx]
    exact (continuous_apply _).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, hd.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/30))] with y hy ha
  rcases le_total (2/3) (y none) with ht | ht
  · exact large_excludes hm hR hy hp ht none
  have h₁ : y (some none) < 1/30 := ha
  have h₂ : 9/10 ≤ width y := by
    have he : width y = 1 - y (some none) / (1-y none) := shape_outer (R := R) hy ht
    rw [he, le_sub_comm, div_le_iff₀ (by linarith : 0 < 1-y none)]
    linarith
  have h₃ : 5/8 < height y := by nlinarith [(height_bounds hm hy).1]
  intro hmem
  have hv := shape_valid hm hR hy
  have he := (div_pos_iff_of_pos_right (hv.gap_pos none)).mp
    (hv.pos.trans_le (Frame.outer_iff.mp hmem).1)
  change 0 < p 1 - R * (height y - 1/2) at he
  linarith [mul_lt_mul_of_pos_left h₃ hR, (abs_le.mp hp.2).2]

/-- The side lies strictly below the box at a repeated parameter. -/
theorem tangent_lt (hR : 0 < R) (hp : Box R p) (u : ℝ) :
    (u+u)*p 0 < p 1 + R/2 + R*(u*u) := by
  have he : p 0 ^ 2 ≤ (R/8)^2 := sq_le_sq.mpr (by simpa [abs_of_pos (by positivity : 0 < R/8)]
    using hp.1)
  apply lt_of_mul_lt_mul_left _ hR.le
  nlinarith [sq_nonneg (R*u-p 0), mul_le_mul_of_nonneg_left (abs_le.mp hp.2).1 hR.le]

/-- The bounded radial part of an outer cone, expressed in the undilated parameters. -/
def truncated (R : ℝ) (p : Plane) (i : Fin m) :
    Set ((Label m → ℝ) × Icc (0 : ℝ) R) :=
  {z | z.2.val * param z.1 i ≤ p 0 ∧ p 0 ≤ z.2.val * param z.1 (i.val+1) ∧
    p 1 = R * (height z.1 - 1/2) + (param z.1 i + param z.1 (i.val+1))*p 0 -
      z.2.val * (height z.1 + param z.1 i * param z.1 (i.val+1))}

theorem closed_truncated (R : ℝ) (p : Plane) (i : Fin m) :
    IsClosed (truncated R p i) := by
  have hu := (continuous_param i.val).comp
    (continuous_fst (X := Label m → ℝ) (Y := Icc (0 : ℝ) R))
  have hv := (continuous_param (i.val+1)).comp
    (continuous_fst (X := Label m → ℝ) (Y := Icc (0 : ℝ) R))
  have hw := (continuous_height (m := m)).comp
    (continuous_fst (X := Label m → ℝ) (Y := Icc (0 : ℝ) R))
  have hl := continuous_subtype_val.comp
    (continuous_snd (X := Label m → ℝ) (Y := Icc (0 : ℝ) R))
  exact (isClosed_le (hl.mul hu) continuous_const).inter
    ((isClosed_le continuous_const (hl.mul hv)).inter
      (isClosed_eq continuous_const
        (((continuous_const.mul (hw.sub continuous_const)).add
          ((hu.add hv).mul continuous_const)).sub (hl.mul (hw.add (hu.mul hv))))))

/-- If a lower side has zero parameter in the limit, every point off
the limiting line is eventually outside the corresponding cell. -/
theorem lower_avoids (hm : 2 ≤ m) (hR : 0 < R) (i : Fin m)
    (hx : x (some (some i)) = 0) (hp : Box R p) (hx₀ : p 0 ≠ 0)
    (hline : param x i ≠ 0 →
      (param x i ^ 2 - height x) * p 0 + (-param x i) * p 1 ≠
        -(param x i) * (R * (height x - 1/2))) :
    ∀ᶠ y in 𝓝[positive (Label m)] x, p ∉ (shape R y).cell (some (some i)) := by
  have he : param x (i.val+1) = param x i := by
    apply sub_eq_zero.mp
    rw [param_step x i, hx, mul_zero, zero_div]
  have hout : x ∉ Prod.fst '' truncated R p i := by
    rintro ⟨⟨y, l⟩, ⟨h₁, h₂, h₃⟩, hxy⟩
    change y = x at hxy
    subst y
    change l.val * param x i ≤ p 0 at h₁
    change p 0 ≤ l.val * param x (i.val+1) at h₂
    change p 1 = R * (height x - 1/2) + (param x i + param x (i.val+1)) * p 0 -
      l.val * (height x + param x i * param x (i.val+1)) at h₃
    rw [he] at h₂ h₃
    have eq := h₂.antisymm h₁
    have hne : param x i ≠ 0 := fun h => hx₀ (by rw [eq,h,mul_zero])
    apply hline hne
    rw [h₃, eq]
    ring
  have hop := (isClosedMap_fst_of_compactSpace _ (closed_truncated R p i)).isOpen_compl
  have he₁ : ∀ᶠ y in 𝓝 x, (param y i + param y (i.val+1))*p 0 <
      p 1 + R/2 + R*(param y i * param y (i.val+1)) := by
    have hu := continuous_param (m := m) i.val
    have hv := continuous_param (m := m) (i.val+1)
    exact ((hu.add hv).mul continuous_const).continuousAt.eventually_lt
      (continuous_const.add (continuous_const.mul (hu.mul hv))).continuousAt
        (by simpa [he] using tangent_lt hR hp (param x i))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hop.mem_nhds hout),
    mem_nhdsWithin_of_mem_nhds he₁] with y hy hy' ht
  intro hmem
  obtain ⟨hr, hl⟩ := Frame.outer_iff.mp hmem
  have hv := shape_valid hm hR hy
  let l := (shape R y).gauge (some i) p
  have hle : l ≤ R := by
    refine (div_le_iff₀ (hv.gap_pos (some i))).mpr ?_
    change (param y i + param y (i.val+1))*p 0 - (p 1 - R*(height y-1/2)) ≤
      R*(height y + param y i * param y (i.val+1))
    linarith
  have hh := hv.contact hl rfl
  exact hy' ⟨⟨y, ⟨l, hv.pos.le.trans hr, hle⟩⟩,
    ⟨hh.1, hh.2, hv.ordinate (i := some i) rfl⟩, rfl⟩

end TopComb.WheelPartitions
