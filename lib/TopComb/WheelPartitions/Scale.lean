module

public import TopComb.WheelPartitions.Parameters
public import TopComb.WheelPartitions.Contacts

/-!
# Control of the dilation in the parabolic model

For a bounded set in the plane choose R so large that the set lies
in the box of radius R / 8. At the upper end of the scale parameter
the central cell contains this box. At the lower end the cell lies
in a vertical strip of vanishing width.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace TopComb.WheelPartitions

variable {m : ℕ} {x : Label m → ℝ} {R : ℝ} {p : Plane}

/-- Coordinate bounds on the support. -/
def Box (R : ℝ) (p : Plane) : Prop := |p 0| ≤ R/8 ∧ |p 1| ≤ R/8

theorem continuous_den : Continuous (den (m := m)) := by unfold den; fun_prop

theorem continuous_width : Continuous (width (m := m)) :=
  continuous_finsetSum _ fun _ _ =>
    (continuous_apply _).div continuous_den fun x => (den_pos x).ne'

theorem continuous_param (i : ℕ) : Continuous (fun x : Label m → ℝ => param x i) := by
  unfold param
  refine (continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)).sub continuous_width
  by_cases h : j.val < i
  · simp only [ite_eq_left h]
    exact (continuous_apply _).div continuous_den fun x => (den_pos x).ne'
  · simp only [ite_eq_right h]
    exact continuous_const

theorem continuous_margin : Continuous (margin (m := m)) :=
  (continuous_width.mul (continuous_width.sub (continuous_param _).abs)).div_const _

theorem continuous_height : Continuous (height (m := m)) :=
  (continuous_width.pow _).sub continuous_margin

theorem continuous_shape_score (hm : 2 ≤ m) (hR : 0 < R) (i : Label m) (p : Plane) :
    ContinuousOn (fun x : Label m → ℝ => (shape R x).score i p) (positive (Label m)) := by
  cases i with
  | none =>
    change ContinuousOn (fun x : Label m → ℝ =>
      x none + max 0 (3*x none-1) * (10*R / margin x)) _
    refine (continuous_apply _).continuousOn.add (ContinuousOn.mul ?_
      (continuousOn_const.div continuous_margin.continuousOn fun x hx => (margin_pos hm hx).ne'))
    fun_prop
  | some i =>
    apply ContinuousOn.div (f := fun x => (shape R x).num p i)
      (g := fun x => (shape R x).gap i) _ _ (fun x hx => ((shape_valid hm hR hx).gap_pos i).ne')
    · cases i with
      | none => exact (continuous_const.sub (continuous_const.mul
          (continuous_height.sub continuous_const))).continuousOn
      | some j =>
        exact (((continuous_param _).add (continuous_param _)).mul continuous_const |>.sub
          (continuous_const.sub (continuous_const.mul
            (continuous_height.sub continuous_const)))).continuousOn
    · cases i with
      | none => exact ((continuous_width.pow _).sub continuous_height).continuousOn
      | some j => exact (continuous_height.add
          ((continuous_param _).mul (continuous_param _))).continuousOn

theorem height_bounds (hm : 2 ≤ m) (hx : x ∈ positive (Label m)) :
    7/8 * width x ^ 2 ≤ height x ∧ height x ≤ 1 := by
  have hw := (abs_nonneg _).trans_lt (param_interior hm hx)
  have hu : width x ≤ 1 := shape_width_le (R := 1) hx
  constructor
  · unfold height margin
    nlinarith [mul_nonneg hw.le (abs_nonneg (param x 1))]
  · unfold height
    nlinarith [margin_pos hm hx]

theorem param_norm (hm : 2 ≤ m) (hx : x ∈ positive (Label m)) {i : ℕ} (hi : i ≤ m) :
    |param x i| ≤ 1 := by
  have hv := shape_valid hm (R := 1) one_pos hx
  have hl : param x 0 ≤ param x i := hv.mono (Nat.zero_le _) hi
  have hu : param x i ≤ param x m := hv.mono hi le_rfl
  rw [param_zero] at hl
  rw [param_end] at hu
  have hw : width x ≤ 1 := shape_width_le (R := 1) hx
  exact abs_le.mpr ⟨(neg_le_neg hw).trans hl, hu.trans hw⟩

theorem small_num (hm : 2 ≤ m) (hR : 0 < R) (hx : x ∈ positive (Label m)) (hp : Box R p)
    (i : Edge m) : (shape R x).num p i < 10*R := by
  obtain ⟨h0, h1⟩ := height_bounds hm hx
  have hl := mul_le_mul_of_nonneg_left (show 0 ≤ height x by nlinarith) hR.le
  have hu := mul_le_mul_of_nonneg_left h1 hR.le
  obtain ⟨ha, hb⟩ := abs_le.mp hp.2
  cases i with
  | none =>
    change p 1 - R*(height x-1/2) < 10*R
    linarith
  | some j =>
    change (param x j + param x (j.val+1))*p 0 - (p 1 - R*(height x-1/2)) < 10*R
    have h₂ := (abs_add_le _ _).trans
      (add_le_add (param_norm hm hx j.isLt.le) (param_norm hm hx j.isLt))
    have h₃ := mul_le_mul h₂ hp.1 (abs_nonneg _) (by norm_num)
    linarith [le_abs_self ((param x j + param x (j.val+1))*p 0),
      abs_mul (param x j + param x (j.val+1)) (p 0)]

theorem large_excludes (hm : 2 ≤ m) (hR : 0 < R) (hx : x ∈ positive (Label m))
    (hp : Box R p) (ht : 2/3 ≤ x none) (i : Edge m) :
    p ∉ (shape R x).cell (some i) := by
  intro hd
  have he : margin x ≤ (shape R x).gap i := by
    have eq : (shape R x).gap none = margin x := sub_sub_cancel _ _
    exact eq ▸ shape_gap hm hR hx i
  have hg := margin_pos hm hx
  have hr : 10*R / margin x ≤ (shape R x).r := by
    have ha : 1 ≤ max 0 (3*x none-1) := le_trans (by linarith) (le_max_right _ _)
    exact (le_mul_of_one_le_left (by positivity) ha).trans (le_add_of_nonneg_left (hx.1 _).le)
  have h₁ := (div_le_iff₀ hg).mp hr
  have h₂ := mul_le_mul_of_nonneg_left he (shape_valid hm hR hx).pos.le
  have h₃ := (le_div_iff₀ (hg.trans_le he)).mp (Frame.outer_iff.mp hd).1
  exact (small_num hm hR hx hp i).not_ge (h₁.trans (h₂.trans h₃))

end TopComb.WheelPartitions
