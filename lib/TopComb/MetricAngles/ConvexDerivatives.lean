module

public import Mathlib.Analysis.Convex.Deriv
public import TopComb.HadamardSpaces.LocalConvexity

/-!
# Convex functions on intervals: support lines and derivatives

* `convexOn_of_support_or_midpoint`: a continuous function on an interval `s` is convex if at each
  interior point `m` of `s` it has a support line from below, or satisfies
  `2 F m ≤ F (m - δ) + F (m + δ)` for arbitrarily small `δ > 0`.
* `exists_support_slope`: a convex function has a support line at each interior point.
* `countable_not_differentiableAt`: a convex function on an interval is differentiable at the
  interior points with countably many exceptions.
* `continuousOn_deriv`: the derivative of a convex function is continuous on the set where it
  exists.
* `convexOn_iff_second_deriv_nonneg`: a twice differentiable function on an open interval is convex
  if and only if its second derivative is not negative.
-/

@[expose] public section

open Set Filter TopComb.HadamardSpaces
open scoped Topology

namespace TopComb.MetricAngles

variable {s : Set ℝ} {F : ℝ → ℝ}

/-- **A criterion for convexity**: at each interior point there is a support line from below, or the
midpoint inequality holds for arbitrarily short intervals. -/
theorem convexOn_of_support_or_midpoint (hs : s.OrdConnected) (hF : ContinuousOn F s)
    (h : ∀ m ∈ interior s, (∃ a, ∀ t ∈ s, F m + a * (t - m) ≤ F t) ∨
      ∃ᶠ δ in 𝓝[>] (0 : ℝ), 2 * F m ≤ F (m - δ) + F (m + δ)) : ConvexOn ℝ s F := by
  refine convexOn_of_forall_lt hs fun u hu v hv huv r hr => ?_
  have hsub : Icc u v ⊆ s := hs.out hu hv
  -- the difference `H` of `F` and its chord
  set k : ℝ := (F v - F u) / (v - u) with hk
  have hkv : k * (v - u) = F v - F u := div_mul_cancel₀ _ (by linarith)
  set H : ℝ → ℝ := fun t => F t - (F u + k * (t - u)) with hH
  have hu0 : H u = 0 := by simp only [hH]; ring
  have hv0 : H v = 0 := by simp only [hH]; linarith
  by_contra! hlt
  have hz : u + r * (v - u) ∈ Icc u v := ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hHz : 0 < H (u + r * (v - u)) := by
    simp only [hH]
    have : k * (u + r * (v - u) - u) = r * (F v - F u) := by rw [← hkv]; ring
    linarith
  have hHc : ContinuousOn H (Icc u v) := (hF.mono hsub).sub (by fun_prop)
  obtain ⟨z₁, hz₁, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨_, hz⟩ hHc
  have hM : 0 < H z₁ := hHz.trans_le (hmax hz)
  -- the first point where the maximum is attained
  set K : Set ℝ := Icc u v ∩ H ⁻¹' {H z₁}
  have hK : IsClosed K := hHc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hKb : BddBelow K := ⟨u, fun x hx => hx.1.1⟩
  have hm : sInf K ∈ K := hK.csInf_mem ⟨z₁, hz₁, rfl⟩ hKb
  set m := sInf K with hmdef
  obtain ⟨hmI, hmH⟩ := hm
  have hmH : H m = H z₁ := hmH
  have hmu : u < m := hmI.1.lt_of_ne fun h => by rw [← h, hu0] at hmH; linarith
  have hmv : m < v := hmI.2.lt_of_ne fun h => by rw [h, hv0] at hmH; linarith
  have hmi : m ∈ interior s :=
    mem_interior_iff_mem_nhds.2 (mem_of_superset (Icc_mem_nhds hmu hmv) hsub)
  rcases h m hmi with ⟨a, ha⟩ | h
  · have h1 := ha u hu
    have h2 := ha v hv
    have h3 : (a - k) * (u - m) ≤ H u - H m := by simp only [hH]; linarith
    have h4 : (a - k) * (v - m) ≤ H v - H m := by simp only [hH]; linarith
    rw [hu0, hmH] at h3
    rw [hv0, hmH] at h4
    rcases le_total a k with h5 | h5 <;> nlinarith
  · obtain ⟨δ, h1, h2⟩ := (h.and_eventually (Ioo_mem_nhdsGT (lt_min (sub_pos.2 hmu)
      (sub_pos.2 hmv)))).exists
    obtain ⟨hδ, h3⟩ := h2
    rw [lt_min_iff] at h3
    have h4 : m - δ ∈ Icc u v := ⟨by linarith, by linarith⟩
    have h5 : m + δ ∈ Icc u v := ⟨by linarith, by linarith⟩
    have h6 : H (m - δ) ≤ H z₁ := hmax h4
    have h7 : H (m + δ) ≤ H z₁ := hmax h5
    have h8 : 2 * H m ≤ H (m - δ) + H (m + δ) := by simp only [hH]; linarith
    have h9 : m ≤ m - δ := csInf_le hKb ⟨h4, le_antisymm h6 (by linarith)⟩
    linarith

/-- A function with a support line from below at each point is convex. -/
theorem convexOn_of_support (hs : Convex ℝ s)
    (h : ∀ m ∈ s, ∃ a, ∀ t ∈ s, F m + a * (t - m) ≤ F t) : ConvexOn ℝ s F := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨c, hc⟩ := h _ (hs hx hy ha hb hab)
  have h1 := mul_le_mul_of_nonneg_left (hc x hx) ha
  have h2 := mul_le_mul_of_nonneg_left (hc y hy) hb
  simp only [smul_eq_mul] at h1 h2 ⊢
  obtain rfl : a = 1 - b := by linarith
  nlinarith

section Convex

variable (hF : ConvexOn ℝ s F) {x : ℝ}
include hF

/-- **Support lines**: a convex function on a set of real numbers has a support line from below at
each interior point. -/
theorem exists_support_slope (hx : x ∈ interior s) : ∃ a, ∀ t ∈ s, F x + a * (t - x) ≤ F t := by
  refine ⟨derivWithin F (Ioi x) x, fun t ht => ?_⟩
  rcases lt_trichotomy t x with h | rfl | h
  · have h1 := (hF.slope_le_leftDeriv_of_mem_interior ht hx h).trans
      (hF.leftDeriv_le_rightDeriv_of_mem_interior hx)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h1
    linarith
  · simp
  · have h1 := hF.rightDeriv_le_slope_of_mem_interior hx ht h
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
    linarith

/-- A convex function has one-sided derivatives at each interior point, and the left derivative is
at most the right derivative. -/
theorem exists_oneSided_deriv (hx : x ∈ interior s) :
    ∃ a b, a ≤ b ∧ HasDerivWithinAt F a (Iic x) x ∧ HasDerivWithinAt F b (Ici x) x :=
  ⟨_, _, hF.leftDeriv_le_rightDeriv_of_mem_interior hx,
    hasDerivWithinAt_Iio_iff_Iic.1 (hF.hasDerivWithinAt_leftDeriv_of_mem_interior hx),
    hasDerivWithinAt_Ioi_iff_Ici.1 (hF.hasDerivWithinAt_rightDeriv_of_mem_interior hx)⟩

/-- **A convex function on an interval is differentiable at all interior points with countably many
exceptions.** -/
theorem countable_not_differentiableAt : {x ∈ interior s | ¬ DifferentiableAt ℝ F x}.Countable := by
  refine PairwiseDisjoint.countable_of_isOpen
    (s := fun x => Ioo (derivWithin F (Iio x) x) (derivWithin F (Ioi x) x)) ?_
    (fun _ _ => isOpen_Ioo) fun x hx => ?_
  · -- the intervals for different points are disjoint
    have key : ∀ x ∈ interior s, ∀ y ∈ interior s, x < y →
        derivWithin F (Ioi x) x ≤ derivWithin F (Iio y) y := fun x hx y hy hxy =>
      (hF.rightDeriv_le_slope_of_mem_interior hx (interior_subset hy) hxy).trans
        (hF.slope_le_leftDeriv_of_mem_interior (interior_subset hx) hy hxy)
    intro x hx y hy hxy
    refine disjoint_left.2 fun z hz hz' => ?_
    rcases hxy.lt_or_gt with h | h
    · linarith [key x hx.1 y hy.1 h, hz.2, hz'.1]
    · linarith [key y hy.1 x hx.1 h, hz.1, hz'.2]
  · rw [nonempty_Ioo]
    refine (hF.leftDeriv_le_rightDeriv_of_mem_interior hx.1).lt_of_ne fun h => hx.2 ?_
    have h1 := hF.hasDerivWithinAt_leftDeriv_of_mem_interior hx.1
    have h2 := hF.hasDerivWithinAt_rightDeriv_of_mem_interior hx.1
    rw [h] at h1
    have h3 := (hasDerivWithinAt_Iio_iff_Iic.1 h1).union (hasDerivWithinAt_Ioi_iff_Ici.1 h2)
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h3
    exact h3.differentiableAt

/-- **The derivative of a convex function is continuous on the set where it exists.** -/
theorem continuousOn_deriv : ContinuousOn (deriv F) {x ∈ interior s | DifferentiableAt ℝ F x} := by
  intro x hx
  have hxs := hx.1
  have hFc : ContinuousAt F x := hx.2.continuousAt
  have hslope (y : ℝ) (hy : y ≠ x) : Tendsto (fun z => slope F z y) (𝓝 x) (𝓝 (slope F x y)) := by
    simp only [slope_def_field]
    exact (tendsto_const_nhds.sub hFc).div (tendsto_const_nhds.sub tendsto_id) (sub_ne_zero.2 hy)
  have hD := hasDerivAt_iff_tendsto_slope.1 hx.2.hasDerivAt
  have hsn : ∀ᶠ y in 𝓝 x, y ∈ s := mem_interior_iff_mem_nhds.1 hxs
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨y, h1, hy, h2⟩ := (((tendsto_order.1 (hD.mono_left (nhdsLT_le_nhdsNE x))).1 c hc).and
      ((eventually_mem_nhdsWithin (s := Iio x)).and (hsn.filter_mono nhdsWithin_le_nhds))).exists
    have hy : y < x := hy
    filter_upwards [nhdsWithin_le_nhds ((tendsto_order.1 (hslope y hy.ne)).1 c h1),
      nhdsWithin_le_nhds (lt_mem_nhds hy), self_mem_nhdsWithin] with z h3 h4 h5
    have h6 : slope F y z ≤ deriv F z :=
      hF.slope_le_deriv h2 (interior_subset h5.1) h4 h5.2
    rw [slope_comm] at h6
    exact h3.trans_le h6
  · obtain ⟨y, h1, hy, h2⟩ := (((tendsto_order.1 (hD.mono_left (nhdsGT_le_nhdsNE x))).2 c hc).and
      ((eventually_mem_nhdsWithin (s := Ioi x)).and (hsn.filter_mono nhdsWithin_le_nhds))).exists
    have hy : x < y := hy
    filter_upwards [nhdsWithin_le_nhds ((tendsto_order.1 (hslope y hy.ne')).2 c h1),
      nhdsWithin_le_nhds (gt_mem_nhds hy), self_mem_nhdsWithin] with z h3 h4 h5
    exact (hF.deriv_le_slope (interior_subset h5.1) h2 h4 h5.2).trans_lt h3

end Convex

/-- **The second derivative test**: a twice differentiable function on an open interval is convex if
and only if its second derivative is not negative. -/
theorem convexOn_iff_second_deriv_nonneg (hs : Convex ℝ s) (hso : IsOpen s) {F' F'' : ℝ → ℝ}
    (h₁ : ∀ t ∈ s, HasDerivAt F (F' t) t) (h₂ : ∀ t ∈ s, HasDerivAt F' (F'' t) t) :
    ConvexOn ℝ s F ↔ ∀ t ∈ s, 0 ≤ F'' t := by
  constructor
  · intro h t ht
    have h3 : MonotoneOn F' s := fun x hx y hy hxy => by
      have := h.monotoneOn_deriv (fun x hx => (h₁ x hx).differentiableAt) hx hy hxy
      rwa [(h₁ x hx).deriv, (h₁ y hy).deriv] at this
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (h₂ t ht)).mono_left
      (nhdsGT_le_nhdsNE t)) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hso.mem_nhds ht)] with y hy hys
    have hy : t < y := hy
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.2 (h3 ht hys hy.le)) (sub_nonneg.2 hy.le)
  · intro h
    refine convexOn_of_hasDerivWithinAt2_nonneg hs
      (fun t ht => (h₁ t ht).continuousAt.continuousWithinAt) (f' := F') (f'' := F'') ?_ ?_ ?_
    all_goals rw [hso.interior_eq]
    · exact fun t ht => (h₁ t ht).hasDerivWithinAt
    · exact fun t ht => (h₂ t ht).hasDerivWithinAt
    · exact h

end TopComb.MetricAngles
