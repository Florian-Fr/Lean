module

public import GeodesicComplexity.OctaFold

@[expose] public section

/-! # Separation of contact times

For opposite face centres, the three contacts of the straight segment in any unfolding occur
at parameters `1/5`, `1/2` and `4/5`. Near this pair the contacts lie in separate thirds of
the segment, as needed for the planner obstruction in Section 3.3 of arXiv:2508.19362.
-/

noncomputable section

open Filter Topology unitInterval

namespace GeodesicComplexity.Octahedron

private theorem close_coords :
    ∀ᶠ x : Vec in 𝓝 centre, ∀ i, Real.sqrt 6 / 4 < x i ∧ x i < Real.sqrt 6 / 2 := by
  refine eventually_all.mpr fun i => ?_
  have hi : ContinuousAt (fun x : Vec => x i) centre :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).continuousAt
  have hp : 0 < Real.sqrt 6 := Real.sqrt_pos_of_pos (by norm_num)
  refine (continuousAt_const.eventually_lt hi ?_).and (hi.eventually_lt continuousAt_const ?_)
  · change Real.sqrt 6 / 4 < Real.sqrt 6 / 3
    linarith
  · change Real.sqrt 6 / 3 < Real.sqrt 6 / 2
    linarith

private theorem bounce_lineMap (i : Fin 3) (x y : Vec) (t : ℝ) :
    bounce i (AffineMap.lineMap x y t) = AffineMap.lineMap (bounce i x) (bounce i y) t := by
  ext j
  simp only [AffineMap.lineMap_apply_module, bounce_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  split <;> ring

private lemma before_of_crossing {x y t s : ℝ} (h : (1 - t) * x + t * y = 0)
    (hxy : y < x) (hs : (1 - s) * x + s * y < 0) : t < s := by
  by_contra! hst
  linarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hxy.le)]

private lemma after_of_crossing {x y t s : ℝ} (h : (1 - t) * x + t * y = 0)
    (hxy : y < x) (hs : 0 < (1 - s) * x + s * y) : s < t := by
  by_contra! hts
  linarith [mul_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr hxy.le)]

/-- For nearby opposite face centres each ordered contact triple on a straight unfolding
occurs in the same three time windows, independently of the order of the planes. -/
theorem eventually_windows (p : Equiv.Perm (Fin 3)) :
    ∀ᶠ z : Vec × Vec in 𝓝 (centre, centre), ∀ a b c : I, ∀ u v w : Vec,
      u (p 0) = 0 → v (p 1) = 0 → w (p 2) = 0 →
      u = AffineMap.lineMap z.1 (imagePoint p z.2) (a : ℝ) →
      bounce (p 0) v = AffineMap.lineMap z.1 (imagePoint p z.2) (b : ℝ) →
      bounce (p 0) (bounce (p 1) w) = AffineMap.lineMap z.1 (imagePoint p z.2) (c : ℝ) →
      (a : ℝ) < 1 / 3 ∧ 1 / 3 < (b : ℝ) ∧ (b : ℝ) < 2 / 3 ∧ 2 / 3 < (c : ℝ) := by
  filter_upwards [continuous_fst.continuousAt.eventually close_coords,
    continuous_snd.continuousAt.eventually close_coords] with z hx hy
  intro a b c u v w hu hv hw ha hb hc
  have hb' := congrArg (bounce (p 0)) hb
  have hc' := congrArg (fun q => bounce (p 1) (bounce (p 0) q)) hc
  simp only [imagePoint, bounce_lineMap, bounce_bounce] at ha hb' hc'
  rw [ha] at hu
  rw [hb'] at hv
  rw [hc'] at hw
  norm_num [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    bounce_apply, Equiv.apply_eq_iff_eq] at hu hv hw
  simp only [← mul_neg] at hu hv hw
  have hx₀ := hx (p 0)
  have hx₁ := hx (p 1)
  have hx₂ := hx (p 2)
  have hy₀ := hy (p 0)
  have hy₁ := hy (p 1)
  have hy₂ := hy (p 2)
  have hp : 0 < Real.sqrt 6 := Real.sqrt_pos_of_pos (by norm_num)
  refine ⟨before_of_crossing hu ?_ ?_, after_of_crossing hv ?_ ?_,
    before_of_crossing hv ?_ ?_, after_of_crossing hw ?_ ?_⟩ <;>
      linarith only [hx₀, hx₁, hx₂, hy₀, hy₁, hy₂, hp]

end GeodesicComplexity.Octahedron
