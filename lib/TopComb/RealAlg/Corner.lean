module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

/-!
# Corners at regular points, and Lagrange multipliers

Let `g : E → F` have a surjective strict derivative `g'` at `y`.

* `exists_corner`: near `y`, for every convex `T ⊆ F` the points `x` with `g x - g y ∈ T` lie in
  one preconnected set inside a given neighbourhood of `y`. In the coordinates
  `ψ x = (x - y) - R g'(x - y) + R (g x - g y)`, `R` a right inverse of `g'`, which have the
  identity as derivative at `y` (inverse function theorem), `g x - g y = g' (ψ x)`, so these
  points correspond to a convex set.
* `exists_lagrange`: if a continuous linear functional `L` attains a local maximum at `y` among
  the points with `g x - g y` in an open cone `T`, then `L = λ ∘ g'` for a functional `λ`
  (Lagrange multipliers): otherwise a direction in `ker g'` raises `L` and stays in the cone.
-/

noncomputable section

open Set Filter Topology Function

namespace TopComb.RealAlg

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Corner charts.** At a point where `g` has a surjective strict derivative, the points near
`y` with `g x - g y` in a convex set `T` form one preconnected set inside `U`. -/
theorem exists_corner {g : E → F} {g' : E →L[ℝ] F} {y : E} (hg : HasStrictFDerivAt g g' y)
    (hsurj : Surjective g') {U : Set E} (hU : U ∈ 𝓝 y) :
    ∃ V ∈ 𝓝 y, ∀ T : Set F, Convex ℝ T → ∃ Q ⊆ U, IsPreconnected Q ∧
      (∀ x ∈ Q, g x - g y ∈ T) ∧ ∀ x ∈ V, g x - g y ∈ T → x ∈ Q := by
  obtain ⟨R, hR⟩ := g'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hgR : ∀ c, g' (R c) = c := fun c => by
    simpa using congrArg (fun L : F →L[ℝ] F => L c) hR
  set ψ : E → E := fun x => (x - y) - R (g' (x - y)) + R (g x - g y)
  have hψg : ∀ x, g' (ψ x) = g x - g y := by
    intro x; simp only [ψ, map_add, map_sub, hgR]; abel
  have hψy : ψ y = 0 := by simp [ψ]
  have hψ : HasStrictFDerivAt ψ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) y := by
    have h1 : HasStrictFDerivAt (fun x : E => x - y) (ContinuousLinearMap.id ℝ E) y :=
      (hasStrictFDerivAt_id y).sub_const y
    have h2 : HasStrictFDerivAt (fun x => R (g' (x - y))) (R.comp g') y := by
      have := (R.comp g').hasStrictFDerivAt.comp y h1
      simpa using this
    have h3 : HasStrictFDerivAt (fun x => R (g x - g y)) (R.comp g') y := by
      have := R.hasStrictFDerivAt.comp y (hg.sub_const (g y))
      simpa using this
    convert (h1.sub h2).add h3 using 1
    ext v; simp
  set e := hψ.toOpenPartialHomeomorph ψ
  have hye : y ∈ e.source := hψ.mem_toOpenPartialHomeomorph_source
  have he : ∀ x, e x = ψ x := fun x => rfl
  have h0t : (0 : E) ∈ e.target := by rw [← hψy]; exact e.map_source hye
  have hsymm0 : e.symm 0 = y := by rw [← hψy, ← he]; exact e.left_inv hye
  have hnhds : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (0 : E) := by
    refine inter_mem (e.open_target.mem_nhds h0t) ?_
    exact e.continuousAt_symm h0t (by rw [hsymm0]; exact hU)
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨e.source ∩ ψ ⁻¹' Metric.ball 0 r, inter_mem (e.open_source.mem_nhds hye)
    (hψ.continuousAt.preimage_mem_nhds (by rw [hψy]; exact Metric.ball_mem_nhds 0 hr)),
    fun T hT => ⟨e.symm '' (Metric.ball 0 r ∩ g' ⁻¹' T), ?_, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨w, hw, rfl⟩; exact (hrsub hw.1).2
  · refine ((convex_ball 0 r).inter (hT.linear_preimage g'.toLinearMap)).isPreconnected.image _ ?_
    exact e.continuousOn_symm.mono fun w hw => (hrsub hw.1).1
  · rintro _ ⟨w, hw, rfl⟩
    rw [← hψg, ← he, e.right_inv (hrsub hw.1).1]
    exact hw.2
  · rintro x ⟨hxs, hxb⟩ hxT
    refine ⟨ψ x, ⟨hxb, ?_⟩, ?_⟩
    · show g' (ψ x) ∈ T; rw [hψg]; exact hxT
    · rw [← he]; exact e.left_inv hxs

omit [FiniteDimensional ℝ E] in
/-- **Lagrange multipliers.** If `L` has a local maximum at `y` among the points `x` with
`g x - g y` in an open cone `T` (nonempty, closed under positive scalars), and `g'` is onto, then
`L` factors through `g'`. -/
theorem exists_lagrange {g : E → F} {g' : E →L[ℝ] F} {y : E} (hg : HasFDerivAt g g' y)
    (hsurj : Surjective g') {T : Set F} (hT : IsOpen T) (hTcone : ∀ c ∈ T, ∀ t : ℝ, 0 < t → t • c ∈ T)
    {s₀ : F} (hs₀ : s₀ ∈ T) {L : E →L[ℝ] ℝ} {V : Set E} (hV : V ∈ 𝓝 y)
    (hmax : ∀ x ∈ V, g x - g y ∈ T → L x ≤ L y) :
    ∃ μ : F →L[ℝ] ℝ, ∀ v, L v = μ (g' v) := by
  obtain ⟨R, hR⟩ := g'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hgR : ∀ c, g' (R c) = c := fun c => by
    simpa using congrArg (fun L : F →L[ℝ] F => L c) hR
  -- `L` vanishes on `ker g'`
  have hker : ∀ u, g' u = 0 → L u = 0 := by
    intro u hu
    by_contra hLu
    -- choose the sign of `u` with `L u > 0`
    obtain ⟨u, hu, hLu⟩ : ∃ u, g' u = 0 ∧ 0 < L u := by
      rcases lt_or_gt_of_ne hLu with h | h
      · exact ⟨-u, by simp [hu], by simpa using h⟩
      · exact ⟨u, hu, h⟩
    set v₀ := R s₀
    obtain ⟨κ, hκ, hκL⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * |L v₀| < L u / 2 := by
      refine ⟨L u / 2 / (|L v₀| + 1), by positivity, ?_⟩
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg (L v₀)]
    set d := u + κ • v₀
    have hgd : g' d = κ • s₀ := by simp [d, hu, v₀, hgR]
    have hLd : 0 < L d := by
      have : -(κ * |L v₀|) ≤ κ * L v₀ := by
        rw [neg_le, ← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hκ.le
      simp only [d, map_add, map_smul, smul_eq_mul]; linarith
    -- the line through `y` in direction `d`
    have hline : HasDerivAt (fun t : ℝ => g (y + t • d)) (g' d) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => y + t • d) d 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add y
      have h2 : HasFDerivAt g g' ((fun t : ℝ => y + t • d) 0) := by simpa using hg
      exact h2.comp_hasDerivAt 0 h1
    have hslope := hline.tendsto_slope_zero_right
    have hT' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (g (y + (0 + t) • d) - g (y + (0 : ℝ) • d)) ∈ T := by
      refine hslope (hT.mem_nhds ?_)
      rw [hgd]; exact hTcone s₀ hs₀ κ hκ
    have hV' : ∀ᶠ t in 𝓝[>] (0 : ℝ), y + t • d ∈ V := by
      have hc : ContinuousAt (fun t : ℝ => y + t • d) 0 := by fun_prop
      have := hc.preimage_mem_nhds (by simpa using hV)
      exact nhdsWithin_le_nhds this
    obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((hT'.and hV').and self_mem_nhdsWithin).exists
    have ht : (0 : ℝ) < t := ht3
    have hmem : g (y + t • d) - g y ∈ T := by
      have := hTcone _ ht1 t ht
      simpa [smul_smul, ht.ne'] using this
    have := hmax _ ht2 hmem
    simp only [map_add, map_smul, smul_eq_mul] at this
    nlinarith
  refine ⟨L.comp R, fun v => ?_⟩
  have h := hker (v - R (g' v)) (by simp [hgR])
  simp only [map_sub] at h
  simp only [ContinuousLinearMap.coe_comp, comp_apply]
  linarith

end TopComb.RealAlg
