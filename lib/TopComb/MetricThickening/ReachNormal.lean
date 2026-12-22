module

public import TopComb.MetricThickening.Reach
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import Mathlib.Tactic.Module

/-!
# Normal rays below the reach

Contracting toward the nearest point by a factor `s ∈ (0,1]` sends the open tube of
radius `τ` onto the tube of radius `sτ`. Invariance of domain gives openness. The
candidate inverse, dilation by `1/s` about the nearest point, gives relative closedness.
On any ball of radius `sτ` centered on the set, the image therefore contains the
whole ball. Dilation gives the exterior-ball inequality for every normal direction.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology

namespace TopComb.HasReachAtLeast

local notation "Eucl" n:max => EuclideanSpace ℝ (Fin n)

variable {d : ℕ} {X : Set (Eucl d)} {τ s : ℝ} (h : HasReachAtLeast X τ) {x y : Eucl d}

private def scale (s : ℝ) (y : Eucl d) : Eucl d :=
  h.proj y + s • (y - h.proj y)

private theorem scale_dist (hs : 0 ≤ s) (y : Eucl d) :
    dist (h.scale s y) (h.proj y) = s * dist y (h.proj y) := by
  rw [scale, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs, dist_eq_norm]

private theorem continuousOn_scale (s : ℝ) : ContinuousOn (h.scale s) (thickening τ X) :=
  h.continuousOn_proj.add ((continuousOn_id.sub h.continuousOn_proj).const_smul s)

private theorem proj_scale (hs : 0 < s) (hs' : s ≤ 1) (hy : y ∈ thickening τ X) :
    h.proj (h.scale s y) = h.proj y := by
  have hm : h.scale s y ∈ thickening τ X := by
    refine mem_thickening_iff.mpr ⟨h.proj y, h.proj_mem hy, ?_⟩
    rw [h.scale_dist hs.le]
    exact (mul_le_of_le_one_left dist_nonneg hs').trans_lt (h.proj_dist_lt hy)
  have heq : dist y (h.scale s y) = (1 - s) * dist y (h.proj y) := by
    rw [dist_eq_norm, show y - h.scale s y = (1 - s) • (y - h.proj y) by unfold scale; module,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs'), dist_eq_norm]
  refine h.proj_eq_of_min hm (h.proj_mem hy) fun z hz ↦ ?_
  rw [h.scale_dist hs.le]
  linarith [dist_triangle y (h.scale s y) z, h.proj_dist_le hy hz]

private theorem leftInvOn_scale (hs : 0 < s) (hs' : s ≤ 1) :
    LeftInvOn (h.scale s⁻¹) (h.scale s) (thickening τ X) := by
  intro y hy
  rw [scale, h.proj_scale hs hs' hy, scale, add_sub_cancel_left, inv_smul_smul₀ hs.ne']
  abel

private theorem scale_inv_mem (hs : 0 < s) (hs' : s ≤ 1)
    (hy : y ∈ thickening (s * τ) X) : h.scale s⁻¹ y ∈ thickening τ X := by
  obtain ⟨p, hp, hpy⟩ := mem_thickening_iff.mp hy
  have hτ : 0 < τ := pos_of_mul_pos_right (dist_nonneg.trans_lt hpy) hs.le
  have hm : y ∈ thickening τ X := thickening_mono (mul_le_of_le_one_left hτ.le hs') X hy
  refine mem_thickening_iff.mpr ⟨h.proj y, h.proj_mem hm, ?_⟩
  rw [h.scale_dist (inv_nonneg.mpr hs.le), inv_mul_lt_iff₀ hs]
  exact (h.proj_dist_le hm hp).trans_lt hpy

private theorem scale_onto (hs : 0 < s) (hs' : s ≤ 1) :
    thickening (s * τ) X ⊆ h.scale s '' thickening τ X := by
  let U := thickening τ X
  let H := h.scale s
  let G := h.scale s⁻¹
  have hU : IsOpen U := isOpen_thickening
  have hleft : LeftInvOn G H U := h.leftInvOn_scale hs hs'
  have hopen : IsOpen (H '' U) :=
    hU.image_of_continuousOn_of_injOn (E := Eucl d) (F := Eucl d)
      (h.continuousOn_scale s) hleft.injOn rfl
  intro y hy
  obtain ⟨p, hp, hpy⟩ := mem_thickening_iff.mp hy
  have hp' : 0 < s * τ := dist_nonneg.trans_lt hpy
  have hτ := pos_of_mul_pos_right hp' hs.le
  have hpm : p ∈ U := mem_thickening_iff.mpr ⟨p, hp, by simpa⟩
  have hfix : H p = p := by simp [H, scale, h.proj_eq_self hτ hp]
  have hn : (ball p (s * τ) ∩ H '' U).Nonempty :=
    ⟨p, mem_ball_self hp', p, hpm, hfix⟩
  refine (convex_ball p (s * τ)).isPreconnected.subset_of_closure_inter_subset
    hopen hn ?_ (mem_ball.mpr hpy)
  rintro z ⟨hz, hb⟩
  have hzm : z ∈ thickening (s * τ) X := ball_subset_thickening hp _ hb
  have hzU : z ∈ U := thickening_mono (mul_le_of_le_one_left hτ.le hs') X hzm
  have hG : G z ∈ U := h.scale_inv_mem hs hs' hzm
  have hcont : ContinuousAt (H ∘ G) z :=
    ((h.continuousOn_scale s).continuousAt (hU.mem_nhds hG)).comp
      ((h.continuousOn_scale s⁻¹).continuousAt (hU.mem_nhds hzU))
  have : (𝓝[H '' U] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  refine ⟨G z, hG, ?_⟩
  apply tendsto_nhds_unique_of_eventuallyEq
    (hcont.continuousWithinAt (s := H '' U)).tendsto continuousWithinAt_id.tendsto
  exact Filter.eventuallyEq_iff_exists_mem.mpr ⟨H '' U, self_mem_nhdsWithin,
    fun _ hw ↦ hleft.rightInvOn_image hw⟩

/-- Projection stays constant when a normal displacement is extended within the tube. -/
private theorem proj_scale_inv (hs : 0 < s) (hs' : s ≤ 1)
    (hy : y ∈ thickening (s * τ) X) : h.proj (h.scale s⁻¹ y) = h.proj y := by
  obtain ⟨z, hz, rfl⟩ := h.scale_onto hs hs' hy
  rw [h.leftInvOn_scale hs hs' hz, h.proj_scale hs hs' hz]

private theorem inner_le_scale (hs : 0 < s) (hs' : s ≤ 1)
    (hy : y ∈ thickening (s * τ) X) (hx : x ∈ X) :
    2 * inner ℝ (y - h.proj y) (x - h.proj y) ≤ s * dist x (h.proj y) ^ 2 := by
  have hm := h.proj_dist_le (h.scale_inv_mem hs hs' hy) hx
  rw [h.proj_scale_inv hs hs' hy] at hm
  have hsq := pow_le_pow_left₀ dist_nonneg hm 2
  let p := h.proj y
  let v := s⁻¹ • (y - p)
  rw [dist_eq_norm, dist_eq_norm] at hsq
  change ‖p + v - p‖ ^ 2 ≤ ‖p + v - x‖ ^ 2 at hsq
  rw [add_sub_cancel_left, show p + v - x = v - (x - p) by abel,
    norm_sub_sq_real, show inner ℝ v (x - p) =
      s⁻¹ * inner ℝ (y - p) (x - p) by exact real_inner_smul_left _ _ _] at hsq
  rw [dist_eq_norm, ← inv_mul_le_iff₀ hs]
  change s⁻¹ * (2 * inner ℝ (y - p) (x - p)) ≤ ‖x - p‖ ^ 2
  linarith

/-- The exterior-ball inequality at the projection of `y`. Multiplication by the
distance to `X` makes the formula valid also when `y ∈ X`. -/
theorem normal_inequality (hy : y ∈ thickening τ X) (hx : x ∈ X) :
    2 * τ * inner ℝ (y - h.proj y) (x - h.proj y) ≤
      dist y (h.proj y) * dist x (h.proj y) ^ 2 := by
  have hlt := h.proj_dist_lt hy
  have hτ := dist_nonneg.trans_lt hlt
  let a := dist y (h.proj y) / τ
  have ha : a < 1 := (div_lt_one hτ).mpr hlt
  have hlim : 2 * inner ℝ (y - h.proj y) (x - h.proj y) ≤ a * dist x (h.proj y) ^ 2 := by
    apply ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi a) tendsto_id).mul_const (dist x (h.proj y) ^ 2))
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds ha)] with s hs hs'
    have has : a < s := hs
    refine h.inner_le_scale ((div_nonneg dist_nonneg hτ.le).trans_lt has) hs'.le ?_ hx
    exact mem_thickening_iff.mpr ⟨h.proj y, h.proj_mem hy, (div_lt_iff₀ hτ).mp has⟩
  have hm := mul_le_mul_of_nonneg_left hlim hτ.le
  rw [← mul_assoc τ a, show τ * a = dist y (h.proj y) by unfold a; field_simp] at hm
  linarith

end TopComb.HasReachAtLeast
