module

public import TopComb.PointedConvergence.Cones
public import TopComb.QuasiIsometries.LargeSpheres
public import TopComb.HyperbolicPlane.ModelBridge

/-!
# Asymptotic cones and the growth of balls

If a metric space `X` with totally bounded balls has a Gromov–Hausdorff asymptotic cone, then for
every `r > 0` and `ε > 0` there is a number `N` such that for all large `R` the ball of radius `r R`
about `p` has an `ε R`-net of at most `N` points. In the hyperbolic space of dimension at least two
the number of points of a ball of radius `R` at mutual distances larger than `R / 2` tends to
infinity with `R`. So hyperbolic spaces do not have a Gromov–Hausdorff asymptotic cone.

## Main results

* `IsAsymptoticCone.exists_ballHasNet`: uniform nets of large balls.
* `not_isAsymptoticCone_hyperbolicSpace`: hyperbolic spaces of dimension at least two have no
  asymptotic cone.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 8.2.13
-/

@[expose] public section

open Filter Metric Module Set Topology TauCeti TopComb.MetricConvergence TopComb.QuasiIsometries
open scoped ENNReal NNReal

namespace TopComb.PointedConvergence

section

variable {X C : Type*} [PseudoMetricSpace X] [PseudoMetricSpace C] {p : X} {o : C} {r ε c : ℝ}
  {N : ℕ}

/-- Nets of balls of scaled spaces. -/
theorem ballHasNet_toScaled_iff (hc : 0 < c) :
    BallHasNet (toScaled c p) r ε N ↔ BallHasNet p (r / c) (ε / c) N := by
  classical
  have hball (x : X) : toScaled c x ∈ closedBall (toScaled c p) r ↔ x ∈ closedBall p (r / c) := by
    rw [toScaled_mem_closedBall_iff, abs_of_pos hc, mem_closedBall, le_div_iff₀' hc]
  have hdist (x y : X) : dist (toScaled c x) (toScaled c y) ≤ ε ↔ dist x y ≤ ε / c := by
    rw [dist_toScaled, abs_of_pos hc, le_div_iff₀' hc]
  constructor
  · rintro ⟨s, hs, hd⟩
    refine ⟨s.image (toScaled c).symm, Finset.card_image_le.trans hs, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := hd _ ((hball x).2 hx)
    obtain ⟨y, rfl⟩ := (toScaled c).surjective y
    exact ⟨y, Finset.mem_image.2 ⟨_, hy, rfl⟩, (hdist x y).1 hxy⟩
  · rintro ⟨s, hs, hd⟩
    refine ⟨s.image (toScaled c), Finset.card_image_le.trans hs, (toScaled c).surjective.forall.2
      fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := hd _ ((hball x).1 hx)
    exact ⟨toScaled c y, Finset.mem_image_of_mem _ hy, (hdist x y).2 hxy⟩

/-- **Uniform nets of large balls.** If a space whose balls are totally bounded, for example a
proper space, has an asymptotic cone, complete or not, then for all `r` and `ε > 0` there is a
number `N` such that for all large `R` the closed ball of radius `r R` has an `ε R`-net of at most
`N` points. -/
theorem IsAsymptoticCone.exists_ballHasNet (h : IsAsymptoticCone p o)
    (hp : ∀ r, TotallyBounded (closedBall p r)) (r : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ R : ℝ in atTop, BallHasNet p (r * R) (ε * R) N := by
  have h1 : UniformNets (fun c : ℝ ↦ toScaled c p) (𝓝[>] 0) := by
    refine TendstoPointed.uniformNets_of_frequently h (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc : 0 < c := hc
    refine totallyBounded_closedBall_iff.2 fun r ε hε ↦ ?_
    obtain ⟨N, hN⟩ := totallyBounded_closedBall_iff.1 hp (r / c) (ε / c) (by positivity)
    exact ⟨N, (ballHasNet_toScaled_iff hc).2 hN⟩
  obtain ⟨N, hN⟩ := h1 r ε hε
  refine ⟨N, ?_⟩
  filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually hN, eventually_gt_atTop 0] with R hR hR0
  simpa only [div_inv_eq_mul] using (ballHasNet_toScaled_iff (inv_pos.2 hR0)).1 hR

/-- A ball with a net of `N` points contains at most `N` points at mutual distances larger than
twice the constant of the net. -/
theorem BallHasNet.packingNumber_le {δ : ℝ≥0} (h : BallHasNet p r ε N) (hε : 2 * ε ≤ δ) :
    packingNumber δ (closedBall p r) ≤ N := by
  obtain ⟨s, hs, hd⟩ := h
  refine iSup₂_le fun t ht ↦ iSup_le fun hsep ↦ ?_
  choose! g hg hxg using hd
  have hinj : InjOn g t := fun x hx y hy hxy ↦ by
    by_contra hne
    have h1 : (δ : ℝ≥0∞) < edist x y := hsep hx hy hne
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg δ.coe_nonneg] at h1
    have h2 := hxg x (ht hx)
    have h3 := hxg y (ht hy)
    rw [← hxy] at h3
    linarith [dist_triangle_right x y (g x)]
  have h1 : t.encard ≤ (s : Set X).encard :=
    Set.encard_le_encard_of_injOn (fun x hx ↦ hg x (ht hx)) hinj
  rw [Set.encard_coe_eq_coe_finsetCard] at h1
  exact h1.trans (by exact_mod_cast hs)

/-- If `X` has an asymptotic cone and totally bounded balls, then for every `ε > 0` the number of
points of the ball of radius `R` at mutual distances larger than `ε R` is bounded for all large
`R`. -/
theorem IsAsymptoticCone.exists_packingNumber_le (h : IsAsymptoticCone p o)
    (hp : ∀ r, TotallyBounded (closedBall p r)) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ R : ℝ in atTop, packingNumber (ε * R).toNNReal (closedBall p R) ≤ N := by
  obtain ⟨N, hN⟩ := h.exists_ballHasNet hp 1 (half_pos hε)
  refine ⟨N, ?_⟩
  filter_upwards [hN, eventually_ge_atTop 0] with R hR hR0
  rw [one_mul] at hR
  exact hR.packingNumber_le (by rw [Real.coe_toNNReal _ (by positivity)]; linarith)

end

/-! ### Hyperbolic spaces -/

/-- **Hyperbolic spaces have no asymptotic cone.** For a real inner product space `V` of finite
dimension at least two, the scaled spaces `c ℍ`, `c → 0`, of the hyperbolic space `ℍ` over `V` do
not converge to any pointed metric space (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 8.2.13, for the hyperbolic plane). -/
theorem not_isAsymptoticCone_hyperbolicSpace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hV : 2 ≤ finrank ℝ V) {C : Type*} [PseudoMetricSpace C]
    (p : HyperbolicSpace V) (o : C) : ¬ IsAsymptoticCone p o := fun h ↦ by
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  replace h := (isAsymptoticCone_iff_base p HyperbolicSpace.origin).1 h
  obtain ⟨N, hN⟩ := h.exists_packingNumber_le
    (fun r ↦ (isCompact_closedBall _ _).totallyBounded) (ε := 1 / 2) (by norm_num)
  obtain ⟨R, hR, hR1⟩ := (hN.and (eventually_ge_atTop (4 * ((N : ℝ) + 1)))).exists
  have hR0 : 0 ≤ R := le_trans (by positivity) hR1
  have h1 : 2 * ((N : ℝ) + 1) ≤ Real.sinh (R / 2) := by
    linarith [Real.self_le_sinh_iff.2 (by positivity : 0 ≤ R / 2)]
  have h2 := natCast_le_packingNumber_closedBall_origin hV (ε := (1 / 2 * R).toNNReal) hR0
    (n := N + 1) (by
      have h3 := Real.sinh_two_mul (R / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at h3
      rw [Real.coe_toNNReal _ (by positivity), h3, one_div, ← div_eq_inv_mul]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right h1 (Real.cosh_pos (R / 2)).le])
  have h4 : N + 1 ≤ N := by exact_mod_cast h2.trans hR
  omega

/-- **The hyperbolic plane has no asymptotic cone**, for the upper half-plane (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 8.2.13). -/
theorem not_isAsymptoticCone_upperHalfPlane {C : Type*} [PseudoMetricSpace C] (p : UpperHalfPlane)
    (o : C) : ¬ IsAsymptoticCone p o := fun h ↦ by
  have hf := HyperbolicPlane.hyperboloidIsometryEquiv.symm.isApproxIsometry
  exact not_isAsymptoticCone_hyperbolicSpace (by simp) HyperbolicSpace.origin o
    (h.of_isApproxIsometry hf _)

end TopComb.PointedConvergence
