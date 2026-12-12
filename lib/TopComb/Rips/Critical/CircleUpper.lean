module

public import TopComb.Rips.Critical.CircleLower
public import TopComb.Rips.Critical.CircleMaxSelector
public import TopComb.Rips.Critical.CirclePeakSpacing

@[expose] public section

/-! # The odd-degree upper bound for circle Rips complexes -/

noncomputable section
namespace TopComb.Rips

open TopComb Real
open scoped InnerProductSpace ENNReal

/-- Choosing a point of maximum evaluation of an odd homogeneous form
gives an odd function whose modulus is at most the circle threshold. -/
theorem exists_odd_circle_modDisc_le (l : ℕ) :
    ∃ f : GeoSphere (2*l+1) → GeoSphere 1, (∀ x, f (-x) = -f x) ∧
      modDisc f ≤ ENNReal.ofReal (2*π*l/(2*(l:ℝ)+1)) := by
  let D := 2*l+1
  let F (x : GeoSphere D) (y : GeoSphere 1) : ℝ :=
    ⟪x.toSphere.val, circleMoment D y.toSphere.val⟫_ℝ
  have hD : Odd D := ⟨l, rfl⟩
  have hc₁ : Continuous (fun x : GeoSphere D => x.toSphere.val) :=
    continuous_subtype_val.comp (GeoSphere.homeomorph D).continuous
  have hc₂ : Continuous (fun y : GeoSphere 1 => circleMoment D y.toSphere.val) :=
    (continuous_circleMoment D).comp
      (continuous_subtype_val.comp (GeoSphere.homeomorph 1).continuous)
  have cont : Continuous (fun p : GeoSphere D × GeoSphere 1 => F p.1 p.2) :=
    continuous_inner.comp ((hc₁.comp continuous_fst).prodMk (hc₂.comp continuous_snd))
  have neg_right (x : GeoSphere D) (y : GeoSphere 1) : F x (-y) = -F x y := by
    change ⟪x.toSphere.val, circleMoment D (-y.toSphere.val)⟫_ℝ = _
    rw [circleMoment_neg hD, inner_neg_right]
  have odd (x : GeoSphere D) (y : GeoSphere 1) : F (-x) (-y) = F x y := by
    rw [neg_right]
    change -⟪-x.toSphere.val, circleMoment D y.toSphere.val⟫_ℝ = _
    rw [inner_neg_left, neg_neg]
  refine exists_odd_argmax_modDisc_le F cont odd ?_
  intro x y z hy hz
  let L := (innerSL ℝ x.toSphere.val).toLinearMap
  have nonzero : L ≠ 0 := by
    intro h
    have hv : L x.toSphere.val = 0 := by rw [h]; rfl
    change ⟪x.toSphere.val, x.toSphere.val⟫_ℝ = 0 at hv
    rw [real_inner_self_eq_norm_sq, Rips.unit] at hv
    norm_num at hv
  have peak (w : Rips.S 1) :
      L (circleMoment D w.val) ≤ L (circleMoment D y.toSphere.val) := hy (GeoSphere.ofSphere w)
  have trough (w : Rips.S 1) :
      L (circleMoment D (-z.toSphere).val) ≤ L (circleMoment D w.val) := by
    change F x (-z) ≤ F x (GeoSphere.ofSphere w)
    have hw := hz (-(GeoSphere.ofSphere w))
    rw [neg_right] at hw ⊢
    linarith
  have hs := moment_peak_spacing hD L nonzero peak trough
  rw [Rips.neg_right] at hs
  rw [GeoSphere.dist_eq_theta]
  have hr : π - π/(D:ℝ) = 2*π*l/(2*(l:ℝ)+1) := by
    push_cast [D]
    field_simp
    ring
  rw [← hr]
  linarith

/-- The odd-degree half of the circle upper bound, with a direct proof. -/
theorem cnk_circle_odd_le (l : ℕ) : cnk 1 (2*l+1) ≤ 2*π*l/(2*(l:ℝ)+1) := by
  obtain ⟨f, hf, h⟩ := exists_odd_circle_modDisc_le l
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ((cnk_le_modDisc f hf).trans h)

/-- The odd-degree equality in Theorem 5.1 of arXiv:2301.00246. -/
theorem cnk_circle_odd (l : ℕ) (hl : 0 < l) : cnk 1 (2*l+1) = 2*π*l/(2*(l:ℝ)+1) :=
  (cnk_circle_odd_le l).antisymm (circleRadius_le_cnk_odd l hl)

/-- Both circle critical scales of Theorem 5.1 of arXiv:2301.00246. -/
theorem cnk_circle (l : ℕ) (hl : 0 < l) :
    cnk 1 (2*l+1) = 2*π*l/(2*(l:ℝ)+1) ∧ cnk 1 (2*l) = 2*π*l/(2*(l:ℝ)+1) :=
  ⟨cnk_circle_odd l hl, cnk_circle_even l hl⟩

end TopComb.Rips
