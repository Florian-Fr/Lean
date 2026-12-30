module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-!
# Closing an odd walk on three concentric circles

For the construction in Lemma 2.1 of *Monochromatic or rainbow triangles in three dimensions*
(Hexagon 2611.01120), either sign can be used for the first angle. If the first angle varies,
at least one of the two sums of angles varies. This suffices by the intermediate value theorem.
-/

@[expose] public section
noncomputable section
namespace TopComb.RamseyTriangle
open Real Set Filter Topology

/-- The radii and increments for a walk through three circles. Its axial points have
separation twice the height. After an odd number of rounds the walk returns to its start. -/
structure Steps (a b c : ℝ) where
  t : ℝ
  r : ℝ
  s : ℝ
  u : ℝ
  α : ℝ
  β : ℝ
  γ : ℝ
  n : ℕ
  k : ℤ
  ht : 0 < t
  ha : 2*t < a
  hb : 2*t < b
  hc : 2*t < c
  hr : 0 < r
  hs : 0 < s
  hu : 0 < u
  ra : r^2 + t^2 = a^2
  sb : s^2 + t^2 = b^2
  uc : u^2 + t^2 = c^2
  ab : r^2 + s^2 - 2*r*s*cos α = c^2
  bc : s^2 + u^2 - 2*s*u*cos β = a^2
  ca : u^2 + r^2 - 2*u*r*cos γ = b^2
  period : (2*(n : ℝ)+1) * (α+β+γ) = (k : ℝ) * (2*π)

variable {a b c : ℝ}

/-- Start the same cycle at its second circle. -/
def Steps.rotate (p : Steps a b c) : Steps b c a :=
  ⟨p.t, p.s, p.u, p.r, p.β, p.γ, p.α, p.n, p.k, p.ht, p.hb, p.hc, p.ha, p.hs, p.hu,
   p.hr, p.sb, p.uc, p.ra, p.bc, p.ca, p.ab, by rw [show p.β+p.γ+p.α = p.α+p.β+p.γ by ring,
     p.period]⟩

private theorem period_between {x y : ℝ} (h : x < y) :
    ∃ (n : ℕ) (k : ℤ), (k : ℝ) * (2*π) ∈ Ioo ((2*(n:ℝ)+1)*x) ((2*(n:ℝ)+1)*y) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * π / (y - x))
  have hπ : 0 < 2*π := by positivity
  have hq : 2*π < (2*(n:ℝ)+1)*(y-x) :=
    (div_lt_iff₀ (sub_pos.mpr h)).mp (hn.trans (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  let t := (2*(n:ℝ)+1)*x / (2*π)
  refine ⟨n, ⌊t⌋ + 1, ?_⟩
  simp only [mem_Ioo, Int.cast_add, Int.cast_one]
  have h₁ := (div_lt_iff₀ hπ).mp (show t < (⌊t⌋ : ℝ) + 1 from Int.lt_floor_add_one t)
  have h₂ := (le_div_iff₀ hπ).mp (Int.floor_le t)
  exact ⟨h₁, by linarith⟩

private theorem period_of_ne {v : ℝ} {f : ℝ → ℝ} (hv : 0 < v)
    (hf : ContinuousOn f (Icc 0 v)) (hne : f 0 ≠ f v) :
    ∃ z ∈ Ioo 0 v, ∃ (n : ℕ) (k : ℤ), (2*(n:ℝ)+1)*f z = (k:ℝ)*(2*π) := by
  rcases hne.lt_or_gt with h|h
  · obtain ⟨n, k, hk⟩ := period_between h
    obtain ⟨z, hz, he⟩ := intermediate_value_Ioo hv.le
      (continuousOn_const.mul hf) hk
    exact ⟨z, hz, n, k, he⟩
  · obtain ⟨n, k, hk⟩ := period_between h
    obtain ⟨z, hz, he⟩ := intermediate_value_Ioo' hv.le
      (continuousOn_const.mul hf) hk
    exact ⟨z, hz, n, k, he⟩

private def rad (a z : ℝ) := √(a^2-z)
private def coeff (a b c z : ℝ) :=
  (a^2+b^2-c^2-2*z) / (2*rad a z*rad b z)
private def angleAt (a b c z : ℝ) := arccos (coeff a b c z)

private theorem coeff_zero (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : a < b+c) (h₂ : b < c+a) (h₃ : c < a+b) :
    coeff a b c 0 ∈ Ioo (-1) 1 := by
  rw [coeff, rad, rad, sub_zero, sub_zero, Real.sqrt_sq ha.le, Real.sqrt_sq hb.le]
  rw [mem_Ioo, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor
  · nlinarith [mul_pos (show 0 < a+b-c by linarith) (show 0 < a+b+c by positivity)]
  · nlinarith [mul_pos (show 0 < c+a-b by linarith) (show 0 < c+b-a by linarith)]

private theorem coeff_cont {z : ℝ} (ha : z < a^2) (hb : z < b^2) (c : ℝ) :
    ContinuousAt (coeff a b c) z := by
  have h : 2 * √(a ^ 2 - z) * √(b ^ 2 - z) ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (sub_pos.2 ha)))
      (Real.sqrt_pos.2 (sub_pos.2 hb))).ne'
  unfold coeff rad
  exact ContinuousAt.div (by fun_prop) (by fun_prop) h

private theorem rad_pos {z : ℝ} (ha : z < a^2) : 0 < rad a z :=
  Real.sqrt_pos.2 (sub_pos.2 ha)

private theorem rad_sq {z : ℝ} (ha : z < a^2) : (rad a z)^2 = a^2-z :=
  Real.sq_sqrt (sub_nonneg.2 ha.le)

private theorem step_eq {z : ℝ} (ha : z < a^2) (hb : z < b^2)
    (h : coeff a b c z ∈ Ioo (-1) 1) :
    (rad a z)^2 + (rad b z)^2 - 2*rad a z*rad b z*cos (angleAt a b c z) = c^2 := by
  rw [angleAt, cos_arccos h.1.le h.2.le, coeff, mul_div_cancel₀ _
    (mul_pos (mul_pos (by norm_num) (rad_pos ha)) (rad_pos hb)).ne', rad_sq ha, rad_sq hb]
  ring

/-- If the angle were constant, the squared cosine rule would give a quadratic with
three distinct roots and nonzero leading coefficient. -/
private theorem angle_varies {v : ℝ} (hv : 0 < v) (ha : v < a^2) (hb : v < b^2)
    (h : ∀ z ∈ Icc 0 v, coeff a b c z ∈ Ioo (-1) 1) :
    ∃ z ∈ Ioc 0 v, angleAt a b c 0 ≠ angleAt a b c z := by
  by_contra! hn
  let d := coeff a b c 0
  have h0 := h 0 (left_mem_Icc.mpr hv.le)
  have hd : 0 < 1-d^2 := by
    change -1 < d ∧ d < 1 at h0
    nlinarith [mul_pos (show 0 < 1-d by linarith) (show 0 < 1+d by linarith)]
  have he (z : ℝ) (hz : z ∈ Icc 0 v) :
      (a^2+b^2-c^2-2*z)^2 = 4*d^2*((a^2-z)*(b^2-z)) := by
    have ha' := hz.2.trans_lt ha
    have hb' := hz.2.trans_lt hb
    have hc : coeff a b c z = d := by
      rcases hz.1.eq_or_lt with rfl | hpos
      · rfl
      have hcos := congrArg Real.cos (hn z ⟨hpos, hz.2⟩)
      unfold angleAt at hcos
      rw [cos_arccos h0.1.le h0.2.le, cos_arccos (h z hz).1.le (h z hz).2.le] at hcos
      exact hcos.symm
    unfold coeff at hc
    rw [(div_eq_iff (mul_pos (mul_pos (by norm_num) (rad_pos ha')) (rad_pos hb')).ne').mp hc,
      ← rad_sq ha', ← rad_sq hb']
    ring
  have heq : 2*v^2*(1-d^2) = 0 := by
    linear_combination he 0 ⟨le_rfl, hv.le⟩ - 2 * he (v/2) ⟨by linarith, by linarith⟩ +
      he v ⟨hv.le, le_rfl⟩
  exact (show 0 < 2*v^2*(1-d^2) by positivity).ne' heq


private theorem close_sum {v : ℝ} {f g h : ℝ → ℝ} (hv : 0 < v)
    (hf : ContinuousOn f (Icc 0 v)) (hg : ContinuousOn g (Icc 0 v))
    (hh : ContinuousOn h (Icc 0 v)) (hne : f 0 ≠ f v) :
    ∃ z ∈ Ioo 0 v, ∃ (a : ℝ) (n : ℕ) (k : ℤ), cos a = cos (f z) ∧
      (2*(n:ℝ)+1)*(a+g z+h z) = (k:ℝ)*(2*π) := by
  by_cases he : f 0 + g 0 + h 0 = f v + g v + h v
  · have hd : -f 0 + g 0 + h 0 ≠ -f v + g v + h v := by
      intro e
      apply hne
      linarith
    obtain ⟨z,hz,n,k,hk⟩ := period_of_ne hv ((hf.neg.add hg).add hh) hd
    exact ⟨z,hz,-f z,n,k,cos_neg _,hk⟩
  · obtain ⟨z,hz,n,k,hk⟩ := period_of_ne hv ((hf.add hg).add hh) he
    exact ⟨z,hz,f z,n,k,rfl,hk⟩

private theorem angle_cont {v : ℝ} (ha : v < a^2) (hb : v < b^2) (c : ℝ) :
    ContinuousOn (angleAt a b c) (Icc 0 v) :=
  fun _ hz => (Real.continuous_arccos.continuousAt.comp
    (coeff_cont (hz.2.trans_lt ha) (hz.2.trans_lt hb) c)).continuousWithinAt

/-- Every nondegenerate triangle gives an odd closed walk with positive axial separation. -/
theorem exists_steps (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : a < b+c) (h₂ : b < c+a) (h₃ : c < a+b) : Nonempty (Steps a b c) := by
  have hA := sq_pos_of_pos ha
  have hB := sq_pos_of_pos hb
  have hC := sq_pos_of_pos hc
  have ev : ∀ᶠ z in 𝓝 (0 : ℝ), z < a^2/4 ∧ z < b^2/4 ∧ z < c^2/4 ∧
      coeff a b c z ∈ Ioo (-1) 1 ∧ coeff b c a z ∈ Ioo (-1) 1 ∧
      coeff c a b z ∈ Ioo (-1) 1 := by
    filter_upwards [gt_mem_nhds (by positivity : 0 < a^2/4),
      gt_mem_nhds (by positivity : 0 < b^2/4), gt_mem_nhds (by positivity : 0 < c^2/4),
      (coeff_cont hA hB c) (isOpen_Ioo.mem_nhds (coeff_zero ha hb hc h₁ h₂ h₃)),
      (coeff_cont hB hC a) (isOpen_Ioo.mem_nhds (coeff_zero hb hc ha h₂ h₃ h₁)),
      (coeff_cont hC hA b) (isOpen_Ioo.mem_nhds (coeff_zero hc ha hb h₃ h₁ h₂))]
      with z d e f g i j using ⟨d,e,f,g,i,j⟩
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ev
  have H (z : ℝ) (hz : z ∈ Icc 0 (ε/2)) := he (show z ∈ Metric.ball 0 ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hz.1]
    linarith [hz.2])
  have e := H (ε/2) (right_mem_Icc.mpr (by positivity))
  have ea : ε/2 < a^2 := by linarith [e.1]
  have eb : ε/2 < b^2 := by linarith [e.2.1]
  obtain ⟨v,hv,hn⟩ := angle_varies (by positivity) ea eb
    (c := c) (fun z hz => (H z hz).2.2.2.1)
  have va := hv.2.trans_lt ea
  have vb := hv.2.trans_lt eb
  have vc : v < c^2 := hv.2.trans_lt (by linarith [e.2.2.1])
  obtain ⟨z,hz,α,n,k,hcos,hk⟩ := close_sum hv.1 (angle_cont va vb c)
    (angle_cont vb vc a) (angle_cont vc va b) hn
  obtain ⟨da,db,dc,hab,hbc,hca⟩ := H z ⟨hz.1.le, hz.2.le.trans hv.2⟩
  have za := hz.2.trans va
  have zb := hz.2.trans vb
  have zc := hz.2.trans vc
  have hsq := Real.sq_sqrt hz.1.le
  exact ⟨⟨√z, rad a z, rad b z, rad c z, α, angleAt b c a z, angleAt c a b z, n, k,
    Real.sqrt_pos.2 hz.1, by nlinarith, by nlinarith, by nlinarith,
    rad_pos za, rad_pos zb, rad_pos zc, by rw [rad_sq za, hsq, sub_add_cancel],
    by rw [rad_sq zb, hsq, sub_add_cancel], by rw [rad_sq zc, hsq, sub_add_cancel],
    by rw [hcos]; exact step_eq za zb hab, step_eq zb zc hbc, step_eq zc za hca, hk⟩⟩

end TopComb.RamseyTriangle
