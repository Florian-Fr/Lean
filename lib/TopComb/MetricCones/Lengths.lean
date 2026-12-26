module

public import TopComb.MetricCones.Sectors
public import TopComb.LengthSpaces.Geodesics
public import TopComb.LengthStructures.FiniteDistance
public import TopComb.LengthStructures.InducedLength
import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# Lengths of curves in cones, and cones that are length spaces

The main result is Theorem 3.6.17 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*
(2001), here for the cones of all curvatures `κ` and for bases with distances that may be infinite.

* `KCone.isLengthSpace_iff`: **the cone `KCone κ X` is a length space if and only if the metric of
  `X` is intrinsic at distances less than `π`** (`IsIntrinsicBelow`).
* `KCone.isGeodesicSpace_iff`: **the cone is a geodesic space if and only if the metric of `X` is
  strictly intrinsic at distances less than `π`** (`IsStrictlyIntrinsicBelow`).

Points at a distance `≥ π` in `X` are joined in the cone through a pole, so nothing is required for
them. For `0 < κ` the base has to be nonempty.

* `KCone.sideDist_le_eVariationOn`: a curve in the cone with the projection `x` to the base is at
  least as long as the third side for the angle `min (length of x) π`.
* `KCone.exists_curve_of_curve`: a curve of length `≤ ℓ < π` in the base gives curves in the cone.
* `exists_edist_eq_pi`: if the cone over a space of diameter `≤ π` with more than two points is a
  length space, but the space is not, then some point has distance `π` from two other points.
  `isIntrinsicBelow_pair`: this fails for two points.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.LengthStructures
open scoped ENNReal NNReal Topology

noncomputable section

namespace TopComb.MetricCones

/-! ### Metrics that are intrinsic below a given distance -/

/-- The metric is **intrinsic at distances less than `R`**: the distance of two points at distance
less than `R` is the infimum of the lengths of the curves that join them. -/
def IsIntrinsicBelow (R : ℝ≥0∞) (X : Type*) [PseudoEMetricSpace X] : Prop :=
  ∀ x y : X, edist x y < R → ∀ c, edist x y < c →
    ∃ γ : ℝ → X, IsCurveJoining γ x y ∧ eVariationOn γ (Icc 0 1) < c

/-- The metric is **strictly intrinsic at distances less than `R`**: two points at distance less
than `R` are joined by a curve whose length is their distance. -/
def IsStrictlyIntrinsicBelow (R : ℝ≥0∞) (X : Type*) [PseudoEMetricSpace X] : Prop :=
  ∀ x y : X, edist x y < R →
    ∃ γ : ℝ → X, IsCurveJoining γ x y ∧ eVariationOn γ (Icc 0 1) = edist x y

section Below

variable {X : Type*} [PseudoEMetricSpace X] {R : ℝ≥0∞}

theorem IsStrictlyIntrinsicBelow.isIntrinsicBelow (h : IsStrictlyIntrinsicBelow R X) :
    IsIntrinsicBelow R X := fun x y hxy _ hc => by
  obtain ⟨γ, hγ, hl⟩ := h x y hxy
  exact ⟨γ, hγ, hl.trans_lt hc⟩

/-- A space is a length space if and only if its metric is intrinsic at all finite distances. -/
theorem isIntrinsicBelow_top_iff : IsIntrinsicBelow ∞ X ↔ IsLengthSpace X :=
  ⟨fun h => IsLengthSpace.of_exists_eVariationOn_lt fun x y c hc =>
      h x y (hc.trans_le le_top) c hc,
    fun _ _ _ _ _ hc => IsLengthSpace.exists_eVariationOn_lt hc⟩

/-- A space is strictly intrinsic if and only if this holds at all finite distances. -/
theorem isStrictlyIntrinsicBelow_top_iff : IsStrictlyIntrinsicBelow ∞ X ↔ IsStrictlyIntrinsic X :=
  ⟨fun h => ⟨fun x y hxy => h x y hxy.lt_top⟩,
    fun _ x y hxy => IsStrictlyIntrinsic.exists_eVariationOn_eq x y hxy.ne⟩

theorem isIntrinsicBelow [IsLengthSpace X] (R : ℝ≥0∞) : IsIntrinsicBelow R X :=
  fun x y hxy => isIntrinsicBelow_top_iff.2 ‹_› x y (hxy.trans_le le_top)

theorem isStrictlyIntrinsicBelow [IsStrictlyIntrinsic X] (R : ℝ≥0∞) :
    IsStrictlyIntrinsicBelow R X :=
  fun x y hxy => isStrictlyIntrinsicBelow_top_iff.2 ‹_› x y (hxy.trans_le le_top)

/-- The metric is intrinsic at distances less than `R` if and only if it agrees there with the
induced length metric. -/
theorem isIntrinsicBelow_iff_intrinsicEDist_eq :
    IsIntrinsicBelow R X ↔ ∀ x y : X, edist x y < R → intrinsicEDist x y = edist x y := by
  refine ⟨fun h x y hxy => (le_of_forall_gt fun c hc => ?_).antisymm (edist_le_intrinsicEDist x y),
    fun h x y hxy c hc => ?_⟩
  · obtain ⟨γ, hγ, hl⟩ := h x y hxy c hc
    rw [intrinsicEDist_eq_iInf_isCurveJoining]
    exact (iInf₂_le γ hγ).trans_lt hl
  · rw [← h x y hxy, intrinsicEDist_eq_iInf_isCurveJoining] at hc
    obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 hc
    obtain ⟨hγ, hl⟩ := iInf_lt_iff.1 hγ
    exact ⟨γ, hγ, hl⟩

end Below

/-- A curve of length at most `ℓ` has a parametrization on `[0, ℓ]` with Lipschitz constant `1`. -/
theorem exists_edist_le_abs_sub {X : Type*} [EMetricSpace X] {γ : ℝ → X} {x y : X} {ℓ : ℝ}
    (hγ : IsCurveJoining γ x y) (hℓ : 0 ≤ ℓ) (h : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal ℓ) :
    ∃ σ : ℝ → X, σ 0 = x ∧ σ ℓ = y ∧
      ∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 ℓ, edist (σ s) (σ t) ≤ ENNReal.ofReal |s - t| := by
  have hy : y ∈ finiteComponent x := mem_finiteComponent.2
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hγ.edist_le.trans h))
  obtain ⟨δ, hδ, hl⟩ := (exists_isCurveJoining_finiteComponent_iff
    (⟨x, self_mem_finiteComponent x⟩ : finiteComponent x) ⟨y, hy⟩
    (P := (· ≤ ENNReal.ofReal ℓ))).2 ⟨γ, hγ, h⟩
  have hBV : BoundedVariationOn δ (Icc 0 1) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl
  obtain ⟨g, hg, hfactor, -⟩ := hBV.exists_arclength_factorization hδ.continuousOn zero_le_one
  set L := (eVariationOn δ (Icc 0 1)).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hLℓ : L ≤ ℓ := ENNReal.toReal_le_of_le_ofReal hℓ hl
  have harg {t : ℝ} (ht : t ∈ Icc 0 ℓ) : min t L ∈ Icc 0 L := ⟨le_min ht.1 hL0, min_le_right _ _⟩
  refine ⟨fun t => (g (min t L) : X), ?_, ?_, fun s hs t ht => ?_⟩
  · have := hfactor (left_mem_Icc.2 zero_le_one)
    simp only [Function.comp_apply, variationOnFromTo.self, hδ.source] at this
    simp only [min_eq_left hL0, this]
  · have := hfactor (right_mem_Icc.2 zero_le_one)
    simp only [Function.comp_apply, variationOnFromTo.eq_of_le _ _ (zero_le_one' ℝ), inter_self,
      hδ.target, ← hL] at this
    simp only [min_eq_right hLℓ, this]
  · refine (hg (harg hs) (harg ht)).trans ?_
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal ((abs_min_sub_min_le_max s L t L).trans (by simp))

namespace KCone

variable {κ : ℝ} {r s : ℝ}

/-! ### Rays and paths through the poles -/

section Rays

variable {X : Type*} [PseudoEMetricSpace X] {x y : X}

private theorem lineMap_mem {t : ℝ} (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hs : 0 ≤ s) (hs' : √κ * s ≤ π)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ r + t * (s - r) ∧ √κ * (r + t * (s - r)) ≤ π := by
  constructor <;> nlinarith [ht.1, ht.2]

/-- The points on one ray at the distances `r` and `s` from the apex are joined by a segment of the
ray. -/
theorem isGeodesicSegment_ray (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hs : 0 ≤ s) (hs' : √κ * s ≤ π)
    (x : X) : IsGeodesicSegment (fun t => mk κ (r + t * (s - r)) x) (mk κ r x) (mk κ s x) := by
  refine ⟨by simp, by simp, fun u hu v hv => ?_⟩
  obtain ⟨h1, h2⟩ := lineMap_mem hr hr' hs hs' hu
  obtain ⟨h3, h4⟩ := lineMap_mem hr hr' hs hs' hv
  rw [dist_mk_mk h1 h2 h3 h4, dist_mk_mk hr hr' hs hs', angDist_self,
    sideDist_of_mul_eq_zero h1 h2 h3 h4 (by simp), sideDist_of_mul_eq_zero hr hr' hs hs' (by simp),
    abs_sub_comm r s, ← abs_mul]
  congr 1
  ring

/-- Points on rays with an angle at least `π` are joined by a shortest path through a pole. -/
theorem exists_isGeodesicSegment_of_angDist_eq_pi (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hs : 0 ≤ s)
    (hs' : √κ * s ≤ π) (h : angDist x y = π) :
    ∃ Γ : ℝ → KCone κ X, IsGeodesicSegment Γ (mk κ r x) (mk κ s y) := by
  have hd := dist_mk_mk hr hr' hs hs' x y
  rw [h] at hd
  rcases le_total (√κ * (r + s)) π with h1 | h1
  · have hx := isGeodesicSegment_ray hr hr' le_rfl (by simp [pi_pos.le]) x
    have hy := isGeodesicSegment_ray le_rfl (by simp [pi_pos.le]) hs hs' y
    rw [mk_zero] at hx hy
    obtain ⟨Γ, hΓ, -⟩ := exists_isGeodesicSegment_through hx hy (by
      rw [dist_apex_right, dist_apex_left, radius_mk hr hr', radius_mk hs hs', hd,
        sideDist_pi hr hr' hs hs' h1])
    exact ⟨Γ, hΓ⟩
  · have hκ : 0 < κ := by
      by_contra hκ
      rw [sqrt_eq_zero_of_nonpos (not_lt.1 hκ), zero_mul] at h1
      exact pi_pos.not_ge h1
    have h2 := sqrt_mul_pi_div_le κ
    have h3 : 0 ≤ π / √κ := by positivity
    have hx := isGeodesicSegment_ray hr hr' h3 h2 x
    have hy := isGeodesicSegment_ray h3 h2 hs hs' y
    rw [mk_pi_div] at hx hy
    obtain ⟨Γ, hΓ, -⟩ := exists_isGeodesicSegment_through hx hy (by
      rw [dist_comm, dist_coapex_left, dist_coapex_left, radius_mk hr hr', radius_mk hs hs', hd,
        sideDist_pi_of_pi_le hκ hr' hs' h1,
        abs_of_nonneg (sub_nonneg.2 ((sqrt_mul_le_iff hκ).1 hr')),
        abs_of_nonneg (sub_nonneg.2 ((sqrt_mul_le_iff hκ).1 hs'))]
      ring)
    exact ⟨Γ, hΓ⟩

end Rays

/-! ### From the base to the cone -/

section Forward

variable {X : Type*} [EMetricSpace X] {x y : X}

/-- **Curves in the cone from curves in the base.** If `x` and `y` are joined by a curve of length
at most `ℓ < π`, then the points with radii `r`, `s` over `x`, `y` are joined by a curve whose
length is at most the third side for the angle `ℓ`. -/
theorem exists_curve_of_curve {γ : ℝ → X} {ℓ : ℝ} (hγ : IsCurveJoining γ x y) (hℓ : 0 ≤ ℓ)
    (hℓ' : ℓ < π) (h : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal ℓ) (hr : 0 ≤ r)
    (hr' : √κ * r ≤ π) (hs : 0 ≤ s) (hs' : √κ * s ≤ π) :
    ∃ Γ : ℝ → KCone κ X, IsCurveJoining Γ (mk κ r x) (mk κ s y) ∧
      eVariationOn Γ (Icc 0 1) ≤ ENNReal.ofReal (sideDist κ r s ℓ) := by
  obtain ⟨σ, h0, h1, hσ⟩ := exists_edist_le_abs_sub hγ hℓ h
  have hl : ℓ - 0 ≤ π := by linarith
  have := isGeodesicSpace_Icc κ hℓ (b := ℓ) (by linarith)
  let σ' : Icc 0 ℓ → X := fun t => σ t
  have hσ' (s t : Icc 0 ℓ) : angDist (σ' s) (σ' t) ≤ angDist s t := by
    rw [← ENNReal.ofReal_le_ofReal_iff (angDist_nonneg _ _), angDist_Icc hl]
    exact (ofReal_angDist_le _ _).trans (hσ s s.2 t t.2)
  obtain ⟨c, hc⟩ := IsGeodesicSpace.exists_isGeodesicSegment
    (mk κ r (⟨0, le_rfl, hℓ⟩ : Icc 0 ℓ)) (mk κ s ⟨ℓ, hℓ, le_rfl⟩)
  refine ⟨map σ' hσ' ∘ c, ?_, ?_⟩
  · have := isCurveJoining_comp (lipschitzWith_map (κ := κ) hσ').continuous hc.isCurveJoining
    rwa [map_mk, map_mk, show σ' ⟨0, le_rfl, hℓ⟩ = x from h0, show σ' ⟨ℓ, hℓ, le_rfl⟩ = y from h1]
      at this
  · refine (LipschitzOnWith.comp_eVariationOn_le
      (lipschitzWith_map (κ := κ) hσ').lipschitzOnWith (mapsTo_univ c (Icc 0 1))).trans ?_
    rw [ENNReal.coe_one, one_mul, hc.eVariationOn_eq, edist_dist, dist_mk_mk hr hr' hs hs',
      angDist_Icc hl]
    simp [abs_of_nonneg hℓ]

/-- **The cone over a strictly intrinsic space**: it is a geodesic space if the metric of `X` is
strictly intrinsic at distances less than `π`. -/
theorem isGeodesicSpace_of_isStrictlyIntrinsicBelow [Nonempty X]
    (h : IsStrictlyIntrinsicBelow (ENNReal.ofReal π) X) : IsGeodesicSpace (KCone κ X) := by
  refine isStrictlyIntrinsic_iff_isGeodesicSpace.1 ⟨fun p q _ => ?_⟩
  obtain ⟨x, hx⟩ := p.exists_eq_mk
  obtain ⟨y, hy⟩ := q.exists_eq_mk
  rw [hx, hy]
  have hp := radius_nonneg p
  have hp' := sqrt_mul_radius_le p
  have hq := radius_nonneg q
  have hq' := sqrt_mul_radius_le q
  rcases (angDist_le_pi x y).lt_or_eq with hxy | hxy
  · have he := ofReal_angDist_of_lt hxy
    obtain ⟨γ, hγ, hl⟩ := h x y ((angDist_lt_iff le_rfl).1 hxy)
    obtain ⟨Γ, hΓ, hΓl⟩ := exists_curve_of_curve hγ (angDist_nonneg x y) hxy (by rw [hl, he])
      hp hp' hq hq'
    refine ⟨Γ, hΓ, le_antisymm ?_ hΓ.edist_le⟩
    rwa [edist_dist, dist_mk_mk hp hp' hq hq']
  · obtain ⟨Γ, hΓ⟩ := exists_isGeodesicSegment_of_angDist_eq_pi hp hp' hq hq' hxy
    exact ⟨Γ, hΓ.isCurveJoining, hΓ.eVariationOn_eq⟩

/-- **The cone over a length space**: it is a length space if the metric of `X` is intrinsic at
distances less than `π`. -/
theorem isLengthSpace_of_isIntrinsicBelow [Nonempty X]
    (h : IsIntrinsicBelow (ENNReal.ofReal π) X) : IsLengthSpace (KCone κ X) := by
  refine IsLengthSpace.of_exists_eVariationOn_lt fun p q c hc => ?_
  obtain ⟨x, hx⟩ := p.exists_eq_mk
  obtain ⟨y, hy⟩ := q.exists_eq_mk
  rw [hx, hy] at hc ⊢
  have hp := radius_nonneg p
  have hp' := sqrt_mul_radius_le p
  have hq := radius_nonneg q
  have hq' := sqrt_mul_radius_le q
  rcases (angDist_le_pi x y).lt_or_eq with hxy | hxy
  · -- a slightly larger angle
    rw [edist_dist, dist_mk_mk hp hp' hq hq'] at hc
    have hcont : Continuous fun θ => ENNReal.ofReal (sideDist κ (radius p) (radius q) θ) :=
      ENNReal.continuous_ofReal.comp (continuous_const.sideDist continuous_const continuous_id κ)
    obtain ⟨ℓ, ⟨h1, h2⟩, h3⟩ := (((hcont.tendsto (angDist x y)).eventually_lt_const hc).and
      (eventually_lt_nhds hxy)).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi (angDist x y))) |>.exists
    obtain ⟨γ, hγ, hl⟩ := h x y ((angDist_lt_iff le_rfl).1 hxy) (ENNReal.ofReal ℓ)
      ((angDist_lt_iff h2.le).1 h3)
    obtain ⟨Γ, hΓ, hΓl⟩ := exists_curve_of_curve hγ ((angDist_nonneg x y).trans (le_of_lt h3)) h2
      hl.le hp hp' hq hq'
    exact ⟨Γ, hΓ, hΓl.trans_lt h1⟩
  · obtain ⟨Γ, hΓ⟩ := exists_isGeodesicSegment_of_angDist_eq_pi hp hp' hq hq' hxy
    exact ⟨Γ, hΓ.isCurveJoining, hΓ.eVariationOn_eq.trans_lt hc⟩

instance [Nonempty X] [IsLengthSpace X] : IsLengthSpace (KCone κ X) :=
  isLengthSpace_of_isIntrinsicBelow (isIntrinsicBelow _)

instance [Nonempty X] [IsStrictlyIntrinsic X] : IsGeodesicSpace (KCone κ X) :=
  isGeodesicSpace_of_isStrictlyIntrinsicBelow (isStrictlyIntrinsicBelow _)

end Forward

/-! ### From the cone to the base -/

section Backward

variable {X : Type*} [PseudoEMetricSpace X]

private theorem min_sum_le (a : ℕ → ℝ≥0∞) (c : ℝ≥0∞) (n : ℕ) :
    min (∑ i ∈ Finset.range n, a i) c ≤ ∑ i ∈ Finset.range n, min (a i) c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rcases le_total c (∑ i ∈ Finset.range n, a i) with h | h
    · rw [min_eq_right h] at ih
      exact (min_le_right _ _).trans (ih.trans le_self_add)
    · rw [min_eq_left h] at ih
      rcases le_total (a n) c with h' | h'
      · rw [min_eq_left h']; exact (min_le_left _ _).trans (by gcongr)
      · rw [min_eq_right h']; exact (min_le_right _ _).trans le_add_self

/-- **The length of a curve in the cone** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 3.6.14). Let the curve have the radii `ρ t` and the projection `x t` to
the base, and let `L` be the length of `x`. Then the curve is at least as long as the third side for
the angle `min L π` and the radii of its ends. No continuity is needed. -/
theorem sideDist_le_eVariationOn {ρ : ℝ → ℝ} {x : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hρ : ∀ t ∈ Icc a b, 0 ≤ ρ t ∧ √κ * ρ t ≤ π) :
    ENNReal.ofReal (sideDist κ (ρ a) (ρ b)
      (min (eVariationOn x (Icc a b)) (ENNReal.ofReal π)).toReal) ≤
        eVariationOn (fun t => mk κ (ρ t) (x t)) (Icc a b) := by
  set L := eVariationOn x (Icc a b) with hL
  set θ := (min L (ENNReal.ofReal π)).toReal with hθ
  have hfin : min L (ENNReal.ofReal π) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have hθ0 : 0 ≤ θ := ENNReal.toReal_nonneg
  have hθπ : θ ≤ π := ENNReal.toReal_le_of_le_ofReal pi_pos.le (min_le_right _ _)
  obtain ⟨ha, ha'⟩ := hρ a (left_mem_Icc.2 hab)
  obtain ⟨hb, hb'⟩ := hρ b (right_mem_Icc.2 hab)
  -- the bound for smaller angles
  have key (θ' : ℝ) (h0 : 0 ≤ θ') (h : θ' < θ) : ENNReal.ofReal (sideDist κ (ρ a) (ρ b) θ') ≤
      eVariationOn (fun t => mk κ (ρ t) (x t)) (Icc a b) := by
    have h1 : ENNReal.ofReal θ' < L := by
      refine lt_of_lt_of_le ?_ (min_le_left L (ENNReal.ofReal π))
      rwa [ENNReal.ofReal_lt_iff_lt_toReal h0 hfin]
    obtain ⟨n, u, hu, hlt⟩ := exists_partition_lt_sum h1
    -- radii with the bounds for all indices
    let v : ℕ → ℝ := fun i => ρ (u (min i n))
    have hv (i : ℕ) : 0 ≤ v i ∧ √κ * v i ≤ π := hρ _ (hu.mem_Icc (min_le_right _ _))
    have h2 := sideDist_le_sum (κ := κ) v (fun i => angDist (x (u i)) (x (u (i + 1)))) hv
      (fun i => angDist_mem _ _) n
    have hv0 : v 0 = ρ a := by simp [v, hu.zero]
    have hvn : v n = ρ b := by simp [v, hu.last]
    rw [hv0, hvn] at h2
    have h3 : θ' ≤ min (∑ i ∈ Finset.range n, angDist (x (u i)) (x (u (i + 1)))) π := by
      refine le_min ?_ (h.le.trans hθπ)
      rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => angDist_nonneg _ _),
        ENNReal.ofReal_sum_of_nonneg fun i _ => angDist_nonneg _ _]
      simp only [ofReal_angDist]
      refine le_trans (le_min hlt.le (ENNReal.ofReal_le_ofReal (h.le.trans hθπ))) (min_sum_le _ _ n)
    calc ENNReal.ofReal (sideDist κ (ρ a) (ρ b) θ')
        ≤ ENNReal.ofReal (∑ i ∈ Finset.range n,
            sideDist κ (v i) (v (i + 1)) (angDist (x (u i)) (x (u (i + 1))))) :=
          ENNReal.ofReal_le_ofReal ((sideDist_le_sideDist ha ha' hb hb' h0 h3
            (min_le_right _ _)).trans h2)
      _ = partitionSum (fun t => mk κ (ρ t) (x t)) n u := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sideDist_nonneg _ _ _ _, partitionSum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          obtain ⟨h4, h5⟩ := hρ _ (hu.mem_Icc hi'.le)
          obtain ⟨h6, h7⟩ := hρ _ (hu.mem_Icc hi')
          rw [edist_dist, dist_mk_mk h4 h5 h6 h7]
          simp only [v, min_eq_left hi'.le, min_eq_left (Nat.succ_le_of_lt hi')]
      _ ≤ _ := partitionSum_le hu
  rcases hθ0.eq_or_lt with h0 | h0
  · -- the angle zero
    refine le_trans ?_ (eVariationOn.edist_le (fun t => mk κ (ρ t) (x t)) (left_mem_Icc.2 hab)
      (right_mem_Icc.2 hab))
    rw [edist_dist, dist_mk_mk ha ha' hb hb']
    exact ENNReal.ofReal_le_ofReal (sideDist_le_sideDist ha ha' hb hb' hθ0
      (h0 ▸ angDist_nonneg _ _) (angDist_le_pi _ _))
  · refine le_of_tendsto (x := 𝓝[<] θ) (f := fun θ' => ENNReal.ofReal (sideDist κ (ρ a) (ρ b) θ'))
      ?_ ?_
    · exact ((ENNReal.continuous_ofReal.comp (continuous_const.sideDist continuous_const
        continuous_id κ)).tendsto θ).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT h0] with θ' hθ' using key θ' hθ'.1.le hθ'.2

/-- A curve that is shorter than the path through a pole avoids the poles. -/
theorem radius_mem_of_eVariationOn_lt {Γ : ℝ → KCone κ X} {p q : KCone κ X}
    (hΓ : IsCurveJoining Γ p q)
    (h : eVariationOn Γ (Icc 0 1) < ENNReal.ofReal (sideDist κ (radius p) (radius q) π))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < radius (Γ t) ∧ √κ * radius (Γ t) < π := by
  have hp := radius_nonneg p
  have hp' := sqrt_mul_radius_le p
  have hq := radius_nonneg q
  have hq' := sqrt_mul_radius_le q
  have h1 : dist p (Γ t) + dist (Γ t) q < sideDist κ (radius p) (radius q) π := by
    have h2 := (edist_add_edist_le_eVariationOn (γ := Γ) ht).trans_lt h
    rw [hΓ.source, hΓ.target, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
      at h2
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 h2
  constructor
  · refine (radius_nonneg _).lt_of_ne fun h0 => h1.not_ge ?_
    rw [radius_eq_zero_iff.1 h0.symm, dist_apex_right, dist_apex_left]
    exact sideDist_le_add hp hp' hq hq' π
  · refine (sqrt_mul_radius_le _).lt_of_ne fun h0 => h1.not_ge ?_
    have hκ : 0 < κ := by
      by_contra hκ
      rw [sqrt_eq_zero_of_nonpos (not_lt.1 hκ), zero_mul] at h0
      exact pi_pos.ne h0
    have h2 := (sqrt_mul_le_iff hκ).1 hp'
    have h3 := (sqrt_mul_le_iff hκ).1 hq'
    rw [radius_eq_pi_div_iff.1 (eq_pi_div_sqrt h0), dist_comm, dist_coapex_left, dist_coapex_left,
      abs_of_nonneg (sub_nonneg.2 h2), abs_of_nonneg (sub_nonneg.2 h3)]
    rcases le_total (√κ * (radius p + radius q)) π with h4 | h4
    · rw [sideDist_pi hp hp' hq hq' h4]
      linarith [(sqrt_mul_le_iff hκ).1 h4]
    · rw [sideDist_pi_of_pi_le hκ hp' hq' h4]
      exact le_of_eq (by ring)

/-- **The projection to the base.** A curve in the cone outside the poles is `t ↦ (ρ t, x t)` with a
continuous curve `x` in the base. -/
theorem exists_base_curve {Γ : ℝ → KCone κ X} {p q : KCone κ X} (hΓ : IsCurveJoining Γ p q)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, 0 < radius (Γ t) ∧ √κ * radius (Γ t) < π) :
    ∃ x : ℝ → X, ContinuousOn x (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, Γ t = mk κ (radius (Γ t)) (x t)) ∧
      ENNReal.ofReal (sideDist κ (radius p) (radius q)
        (min (eVariationOn x (Icc 0 1)) (ENNReal.ofReal π)).toReal) ≤ eVariationOn Γ (Icc 0 1) := by
  have h1 (t : ℝ) : ∃ x : X, t ∈ Icc (0 : ℝ) 1 → Γ t = mk κ (radius (Γ t)) x := by
    have : Nonempty X := by
      obtain ⟨h1, h2⟩ := h 0 (left_mem_Icc.2 zero_le_one)
      rcases eq_apex_or_eq_coapex_or_exists (Γ 0) with h3 | h3 | ⟨-, x, -⟩
      · rw [h3, radius_apex] at h1; exact (lt_irrefl _ h1).elim
      · rw [h3, radius_coapex] at h1 h2
        have h4 : √κ ≠ 0 := fun h => by simp [h] at h1
        rw [mul_div_cancel₀ _ h4] at h2
        exact (lt_irrefl _ h2).elim
      · exact ⟨x⟩
    obtain ⟨x, hx⟩ := (Γ t).exists_eq_mk
    exact ⟨x, fun _ => hx⟩
  choose x hx using h1
  refine ⟨x, continuousOn_base h (hΓ.continuousOn.congr fun t ht => (hx t ht).symm), hx, ?_⟩
  have h2 := sideDist_le_eVariationOn (κ := κ) (ρ := fun t => radius (Γ t)) (x := x)
    (zero_le_one' ℝ) fun t ht => ⟨(h t ht).1.le, (h t ht).2.le⟩
  rw [eVariationOn.congr fun t ht => (hx t ht).symm, hΓ.source, hΓ.target] at h2
  exact h2

end Backward

section Iff

variable {X : Type*} [EMetricSpace X]

/-- A short curve in the cone between points with the same radius `ρ` gives a curve in the base. -/
private theorem exists_curve_base {ρ ℓ : ℝ} (hρ : 0 < ρ) (hρ' : √κ * ρ < π) (hℓ : 0 ≤ ℓ)
    (hℓ' : ℓ < π) {x y : X} {Γ : ℝ → KCone κ X} (hΓ : IsCurveJoining Γ (mk κ ρ x) (mk κ ρ y))
    (h : eVariationOn Γ (Icc 0 1) ≤ ENNReal.ofReal (sideDist κ ρ ρ ℓ)) :
    ∃ γ : ℝ → X, IsCurveJoining γ x y ∧ eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal ℓ := by
  have hlt := sideDist_lt_sideDist hρ hρ' hρ hρ' hℓ hℓ' le_rfl
  have h1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) := radius_mem_of_eVariationOn_lt hΓ (by
    rw [radius_mk hρ.le hρ'.le, radius_mk hρ.le hρ'.le]
    exact h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sideDist_nonneg _ _ _ _)).2 hlt)) ht
  obtain ⟨γ, hγ, hγΓ, hl⟩ := exists_base_curve hΓ fun t ht => h1 ht
  have e {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : X} (hz : Γ t = mk κ ρ z) : γ t = z := by
    have h2 := hγΓ t ht
    rw [hz, radius_mk hρ.le hρ'.le, mk_eq_mk_iff hρ.le hρ'.le hρ.le hρ'.le] at h2
    rcases h2.2 with h2 | h2 | h2
    exacts [(hρ.ne' h2).elim, (hρ'.ne h2).elim, (edist_eq_zero.1 h2).symm]
  refine ⟨γ, ⟨hγ, e (left_mem_Icc.2 zero_le_one) hΓ.source,
    e (right_mem_Icc.2 zero_le_one) hΓ.target⟩, ?_⟩
  rw [radius_mk hρ.le hρ'.le, radius_mk hρ.le hρ'.le] at hl
  have h3 := (ENNReal.ofReal_le_ofReal_iff (sideDist_nonneg _ _ _ _)).1 (hl.trans h)
  by_contra! h4
  have h5 : ℓ < (min (eVariationOn γ (Icc 0 1)) (ENNReal.ofReal π)).toReal := by
    rw [← ENNReal.ofReal_lt_iff_lt_toReal hℓ
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))]
    exact lt_min h4 ((ENNReal.ofReal_lt_ofReal_iff pi_pos).2 hℓ')
  exact h3.not_gt (sideDist_lt_sideDist hρ hρ' hρ hρ' hℓ h5
    (ENNReal.toReal_le_of_le_ofReal pi_pos.le (min_le_right _ _)))

/-- If the cone is a length space, then the metric of the base is intrinsic at distances less than
`π`. -/
theorem isIntrinsicBelow_of_isLengthSpace (κ : ℝ) [IsLengthSpace (KCone κ X)] :
    IsIntrinsicBelow (ENNReal.ofReal π) X := fun x y hxy c hc => by
  obtain ⟨ρ, hρ, h0⟩ := exists_radius κ
  have hρ' : √κ * ρ < π := by linarith [pi_pos]
  have h1 := (angDist_lt_iff le_rfl).2 hxy
  have h2 : ENNReal.ofReal (angDist x y) < min c (ENNReal.ofReal π) := by
    rw [ofReal_angDist_of_lt h1]; exact lt_min hc hxy
  obtain ⟨ℓ, hℓ, hℓc⟩ : ∃ ℓ : ℝ, angDist x y < ℓ ∧ ENNReal.ofReal ℓ < min c (ENNReal.ofReal π) :=
    (((ENNReal.continuous_ofReal.tendsto _).eventually_lt_const h2).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (angDist x y)))).exists.imp
        fun _ h => h.symm
  have hℓ0 := (angDist_nonneg x y).trans hℓ.le
  have hℓπ : ℓ < π := (ENNReal.ofReal_lt_ofReal_iff pi_pos).1 (hℓc.trans_le (min_le_right _ _))
  obtain ⟨Γ, hΓ, hl⟩ := IsLengthSpace.exists_eVariationOn_lt (x := mk κ ρ x) (y := mk κ ρ y)
    (c := ENNReal.ofReal (sideDist κ ρ ρ ℓ)) (by
      rw [edist_dist, dist_mk_mk hρ.le hρ'.le hρ.le hρ'.le]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sideDist_nonneg _ _ _ _)).2
        (sideDist_lt_sideDist hρ hρ' hρ hρ' (angDist_nonneg _ _) hℓ hℓπ.le))
  obtain ⟨γ, hγ, hγl⟩ := exists_curve_base hρ hρ' hℓ0 hℓπ hΓ hl.le
  exact ⟨γ, hγ, hγl.trans_lt (hℓc.trans_le (min_le_left _ _))⟩

/-- If the cone is a geodesic space, then the metric of the base is strictly intrinsic at distances
less than `π`. -/
theorem isStrictlyIntrinsicBelow_of_isGeodesicSpace (κ : ℝ) [IsGeodesicSpace (KCone κ X)] :
    IsStrictlyIntrinsicBelow (ENNReal.ofReal π) X := fun x y hxy => by
  obtain ⟨ρ, hρ, h0⟩ := exists_radius κ
  have hρ' : √κ * ρ < π := by linarith [pi_pos]
  have h1 := (angDist_lt_iff le_rfl).2 hxy
  obtain ⟨Γ, hΓ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (mk κ ρ x) (mk κ ρ y)
  obtain ⟨γ, hγ, hγl⟩ := exists_curve_base hρ hρ' (angDist_nonneg x y) h1 hΓ.isCurveJoining (by
    rw [hΓ.eVariationOn_eq, edist_dist, dist_mk_mk hρ.le hρ'.le hρ.le hρ'.le])
  exact ⟨γ, hγ, (hγl.trans (ofReal_angDist_of_lt h1).le).antisymm hγ.edist_le⟩

/-- **Cones that are length spaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Theorem 3.6.17, for the cones of all curvatures): the cone over `X` is a length
space if and only if the metric of `X` is intrinsic at distances less than `π`. -/
theorem isLengthSpace_iff [Nonempty X] :
    IsLengthSpace (KCone κ X) ↔ IsIntrinsicBelow (ENNReal.ofReal π) X :=
  ⟨fun _ => isIntrinsicBelow_of_isLengthSpace κ, isLengthSpace_of_isIntrinsicBelow⟩

/-- **Cones that are geodesic spaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Theorem 3.6.17, for the cones of all curvatures): the cone over `X` is a geodesic
space if and only if the metric of `X` is strictly intrinsic at distances less than `π`. -/
theorem isGeodesicSpace_iff [Nonempty X] :
    IsGeodesicSpace (KCone κ X) ↔ IsStrictlyIntrinsicBelow (ENNReal.ofReal π) X :=
  ⟨fun _ => isStrictlyIntrinsicBelow_of_isGeodesicSpace κ,
    isGeodesicSpace_of_isStrictlyIntrinsicBelow⟩

end Iff

end KCone

/-- **Two points at the distance `π`** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 3.6.18). Let `X` have distances at most `π` and more than two points. If
the metric is intrinsic at distances less than `π`, for example if a cone over `X` is a length
space, but `X` is not a length space, then some point has the distance `π` from two other points. -/
theorem exists_edist_eq_pi {X : Type*} [EMetricSpace X]
    (hd : ∀ x y : X, edist x y ≤ ENNReal.ofReal π) (h3 : ∀ x y : X, ∃ z, z ≠ x ∧ z ≠ y)
    (h : IsIntrinsicBelow (ENNReal.ofReal π) X) (hX : ¬ IsLengthSpace X) :
    ∃ x y z : X, y ≠ z ∧ edist x y = ENNReal.ofReal π ∧ edist x z = ENNReal.ofReal π := by
  by_contra! hc
  have hi := isIntrinsicBelow_iff_intrinsicEDist_eq.1 h
  refine hX (isLengthSpace_iff_edist_eq_intrinsicEDist.2 fun x y => ?_)
  rcases (hd x y).lt_or_eq with hxy | hxy
  · exact (hi x y hxy).symm
  obtain ⟨z, hzx, hzy⟩ := h3 x y
  have h1 : edist z y < ENNReal.ofReal π := (hd z y).lt_of_ne fun h => hc y x z hzx.symm
    (by rwa [edist_comm]) (by rwa [edist_comm])
  have h2 : 0 < edist z y := edist_pos.2 hzy
  obtain ⟨γ, hγ, -⟩ := h z y h1 _ h1
  refine (edist_le_intrinsicEDist x y).antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  -- a point `w ≠ y` near `y`
  obtain ⟨δ, hδ0, hδ⟩ := exists_between (lt_min (ENNReal.coe_pos.2 hε) h2)
  have hcont : ContinuousOn (fun t => edist (γ t) y) (Icc 0 1) :=
    (continuous_id.edist continuous_const).comp_continuousOn hγ.continuousOn
  obtain ⟨t, -, ht : edist (γ t) y = δ⟩ : δ ∈ (fun t => edist (γ t) y) '' Icc 0 1 :=
    isPreconnected_Icc.intermediate_value (right_mem_Icc.2 zero_le_one)
      (left_mem_Icc.2 zero_le_one) hcont
      ⟨by simp [hγ.target], by simpa [hγ.source] using (hδ.trans_le (min_le_right _ _)).le⟩
  have hw : γ t ≠ y := edist_pos.1 (ht ▸ hδ0)
  have h4 : edist x (γ t) < ENNReal.ofReal π := (hd _ _).lt_of_ne fun h => hc x (γ t) y hw h hxy
  have h5 : edist (γ t) y < ENNReal.ofReal π :=
    (ht.le.trans_lt (hδ.trans_le (min_le_right _ _))).trans h1
  calc intrinsicEDist x y ≤ intrinsicEDist x (γ t) + intrinsicEDist (γ t) y :=
        intrinsicEDist_triangle _ _ _
    _ = edist x (γ t) + edist (γ t) y := by rw [hi _ _ h4, hi _ _ h5]
    _ ≤ edist x y + ε := by
        rw [hxy]
        exact add_le_add h4.le (ht.le.trans (hδ.trans_le (min_le_left _ _)).le)

/-- In `exists_edist_eq_pi` the number of points matters: for two points at the distance `π` the
cones are length spaces, and the space is not. -/
theorem isIntrinsicBelow_pair :
    IsIntrinsicBelow (ENNReal.ofReal π) ({0, π} : Set ℝ) ∧ ¬ IsLengthSpace ({0, π} : Set ℝ) := by
  have h0 : (0 : ℝ) ∈ ({0, π} : Set ℝ) := by simp
  have h1 : π ∈ ({0, π} : Set ℝ) := by simp
  constructor
  · intro x y hxy c hc
    have : x = y := by
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq] at hxy
      obtain ⟨x, rfl | rfl⟩ := x <;> obtain ⟨y, rfl | rfl⟩ := y
      · rfl
      · simp [abs_of_pos pi_pos] at hxy
      · simp [abs_of_pos pi_pos] at hxy
      · rfl
    subst this
    exact ⟨fun _ => x, ⟨continuousOn_const, rfl, rfl⟩, by
      rw [eVariationOn.constant_on (by simp [Set.Subsingleton])]; simpa using hc⟩
  · intro h
    obtain ⟨γ, hγ, -⟩ := IsLengthSpace.exists_eVariationOn_lt (x := (⟨0, h0⟩ : ({0, π} : Set ℝ)))
      (y := ⟨π, h1⟩) (c := ∞) (by rw [edist_dist]; exact ENNReal.ofReal_lt_top)
    obtain ⟨t, -, ht⟩ : π / 2 ∈ (fun t => (γ t : ℝ)) '' Icc 0 1 :=
      isPreconnected_Icc.intermediate_value (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one) (continuous_subtype_val.comp_continuousOn hγ.continuousOn)
        ⟨by simpa [hγ.source] using pi_div_two_pos.le, by simp [hγ.target, pi_pos.le]⟩
    have h2 := (γ t).2
    simp only [ht, mem_insert_iff, mem_singleton_iff] at h2
    rcases h2 with h2 | h2 <;> linarith [pi_pos]

end TopComb.MetricCones
