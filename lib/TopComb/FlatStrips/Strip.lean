module

public import TopComb.SplittingTheorem.Parallel
public import TopComb.SplittingTheorem.Splitting
public import TopComb.LengthSpaces.Hadamard

/-!
# Flat strips in spaces of nonpositive curvature

Let `X` be a CAT(0) space (`TauCeti.IsCATZeroSpace`), and let `γ` and `σ` be lines in `X`, that is,
isometric embeddings of `ℝ`, such that the distance of `γ t` and `σ t` is bounded.

* `exists_dist_sq_eq_of_bounded`: the distances between the points of the two lines are those of two
  parallel lines in the Euclidean plane, `d(γ s, σ t)² = (s - (t + a))² + c`.
* `exists_flatStrip`: the **flat strip theorem**: the two lines bound a convex set that is isometric
  to the strip `ℝ × [0, w]` in the Euclidean plane.

The space need not be complete. The first statement follows from the convexity of `t ↦ d(γ t, σ (t +
r))` and of `t ↦ d(p, σ t)² - t²`, and from the inequality `d(x, v)² + d(y, u)² ≤ d(x, u)² + d(y,
v)² + 2 d(x, y) d(u, v)` for four points; angles are not used.

The flat strip theorem is Theorem 9.2.29 in D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001), and Theorem II.2.13 in M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive
Curvature* (1999).
-/

@[expose] public section

open Set TauCeti TopComb.LengthSpaces TopComb.SplittingTheorem

namespace TopComb.FlatStrips

variable {X : Type*} [MetricSpace X]

/-- An isometric image of a geodesic space in a CAT(0) space is geodesically convex. -/
theorem isGeodConvex_range [IsCATZeroSpace X] {Y : Type*} [PseudoMetricSpace Y] [IsGeodesicSpace Y]
    {f : Y → X} (hf : Isometry f) : IsGeodConvex (range f) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ m hm
  obtain ⟨τ, hτ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
  · rw [hf.dist_eq, ← h0] at hm
    refine ⟨x, dist_eq_zero.1 ?_⟩
    linarith [dist_nonneg (x := f x) (y := m), dist_nonneg (x := m) (y := f y)]
  have hu : dist (f x) m / dist x y ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h0).2 (by
    rw [← hf.dist_eq x y]
    linarith [dist_nonneg (x := m) (y := f y)])⟩
  have hτ' := hτ.comp_isometry hf
  refine ⟨τ (dist (f x) m / dist x y), ?_⟩
  have h1 := hτ'.dist_source_apply hu
  rw [hf.dist_eq x y, div_mul_cancel₀ _ h0.ne'] at h1
  exact (dist_eq_zero.1 ((IsCATSpace.isCATOn (κ := 0) univ).dist_eq_zero_of_between (mem_univ (f x))
    (mem_univ (f y)) (mem_univ _) (by simp [Real.pi_pos]) hm (hτ'.dist_add_dist hu) h1.symm))

/-- A geodesically convex set in a geodesic space is a geodesic space. -/
theorem isGeodesicSpace_of_isGeodConvex [IsGeodesicSpace X] {C : Set X} (hC : IsGeodConvex C) :
    IsGeodesicSpace C where
  exists_isGeodesicSegment x y := by
    obtain ⟨τ, h⟩ := IsGeodesicSpace.exists_isGeodesicSegment x.1 y.1
    refine ⟨fun t => ⟨τ (projIcc 0 1 zero_le_one t).1,
      hC.apply_mem h x.2 y.2 (projIcc 0 1 zero_le_one t).2⟩, Subtype.ext ?_, Subtype.ext ?_,
      fun s hs t ht => ?_⟩
    · simp [h.source]
    · simp [h.target]
    · rw [Subtype.dist_eq, Subtype.dist_eq, projIcc_of_mem _ hs, projIcc_of_mem _ ht]
      exact h.dist_eq s hs t ht

/-- A closed interval is a geodesic space. -/
theorem isGeodesicSpace_Icc (a b : ℝ) : IsGeodesicSpace (Icc a b) :=
  isGeodesicSpace_of_isGeodConvex fun x hx y hy m hm => by
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq] at hm
    constructor <;> by_contra! h
    · rw [abs_of_nonneg (by linarith [hx.1] : 0 ≤ x - m),
        abs_of_nonpos (by linarith [hy.1] : m - y ≤ 0)] at hm
      have : |x - y| < x - m + (y - m) :=
        abs_sub_lt_iff.2 ⟨by linarith [hy.1], by linarith [hx.1]⟩
      linarith
    · rw [abs_of_nonpos (by linarith [hx.2] : x - m ≤ 0),
        abs_of_nonneg (by linarith [hy.2] : 0 ≤ m - y)] at hm
      have : |x - y| < m - x + (m - y) :=
        abs_sub_lt_iff.2 ⟨by linarith [hx.2], by linarith [hy.2]⟩
      linarith

/-- If `d² ≤ x² + h` for a large number `x`, then `d ≤ x + ε`. -/
theorem exists_le_add_of_sq_le (h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ x, T ≤ x → ∀ d : ℝ, d ^ 2 ≤ x ^ 2 + h → d ≤ x + ε := by
  refine ⟨|h| / (2 * ε), fun x hx d hd => ?_⟩
  have h0 : 0 ≤ |h| / (2 * ε) := by positivity
  have h1 : |h| ≤ x * (2 * ε) := (div_le_iff₀ (by positivity)).1 hx
  refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
  nlinarith [le_abs_self h]

variable [IsCATZeroSpace X] {γ σ : ℝ → X}

/-- If the distance of `γ t` and `σ t` is bounded, then `d(γ t, σ (t + r))` does not depend on `t`.
-/
theorem dist_apply_add_eq (hγ : Isometry γ) (hσ : Isometry σ) (h : ∃ C, ∀ t, dist (γ t) (σ t) ≤ C)
    (r t : ℝ) : dist (γ t) (σ (t + r)) = dist (γ 0) (σ r) := by
  obtain ⟨C, hC⟩ := h
  have hb (t : ℝ) : 0 ≤ C + |r| - dist (γ t) (σ (t + r)) := by
    have h1 := dist_triangle (γ t) (σ t) (σ (t + r))
    rw [hσ.dist_eq, dist_comm t, Real.dist_eq, add_sub_cancel_left] at h1
    linarith [hC t]
  have key := eq_affine_of_concave (f := fun t => C + |r| - dist (γ t) (σ (t + r)))
    (fun a b u hu hu' => by
      have h1 := dist_apply_apply_le (isGeodesicSegment_of_isometry hγ a b)
        (isGeodesicSegment_of_isometry hσ (a + r) (b + r)) ⟨hu, hu'⟩
      rw [show (1 - u) * (a + r) + u * (b + r) = (1 - u) * a + u * b + r by ring] at h1
      linear_combination h1) fun t => add_nonneg (hb t) (hb (-t))
  have h0 := eq_zero_of_forall_affine_nonneg fun t => (hb t).trans_eq (key t)
  have h1 := key t
  rw [h0, mul_zero, add_zero, zero_add] at h1
  linarith

/-- **Two lines at bounded distance in a CAT(0) space are parallel as in the Euclidean plane**: if
the distance of `γ t` and `σ t` is bounded, then `d(γ s, σ t)² = (s - (t + a))² + c` for some
numbers `a` and `c ≥ 0`. -/
theorem exists_dist_sq_eq_of_bounded (hγ : Isometry γ) (hσ : Isometry σ)
    (h : ∃ C, ∀ t, dist (γ t) (σ t) ≤ C) :
    ∃ a c : ℝ, 0 ≤ c ∧ ∀ s t, dist (γ s) (σ t) ^ 2 = (s - (t + a)) ^ 2 + c := by
  have hd (s t : ℝ) : dist (γ s) (σ t) = dist (γ 0) (σ (t - s)) := by
    rw [← dist_apply_add_eq hγ hσ h (t - s) s, add_sub_cancel]
  set g : ℝ → ℝ := fun r => dist (γ 0) (σ r) ^ 2 - r ^ 2 with hg
  have key := eq_affine_of_concave (f := fun r => g 0 - g r) (fun a b u hu hu' => by
      have h1 := (isGeodesicSegment_of_isometry hσ a b).dist_sq_le (γ 0) ⟨hu, hu'⟩
      rw [hσ.dist_eq, Real.dist_eq, sq_abs] at h1
      simp only [hg]
      linear_combination h1) fun s => by
    have h1 := catZero_quadrilateral_inequality (γ 0) (γ s) (σ 0) (σ s)
    rw [hd s 0, hd s s, zero_sub, sub_self, hγ.dist_eq, hσ.dist_eq, Real.dist_eq, zero_sub, abs_neg,
      mul_assoc, abs_mul_abs_self] at h1
    simp only [hg]
    linarith
  set m := g 0 - g 1 with hm
  have e (r : ℝ) : dist (γ 0) (σ r) ^ 2 = (r - m / 2) ^ 2 + (g 0 - (m / 2) ^ 2) := by
    have := key r
    simp only [sub_self, sub_zero, zero_add] at this
    have h2 : g r = dist (γ 0) (σ r) ^ 2 - r ^ 2 := rfl
    linear_combination -this - h2
  refine ⟨-(m / 2), g 0 - (m / 2) ^ 2, ?_, fun s t => ?_⟩
  · have := e (m / 2)
    rw [sub_self, zero_pow two_ne_zero, zero_add] at this
    exact this ▸ sq_nonneg _
  · rw [hd, e]
    ring

/-- Lines at bounded distance in a CAT(0) space are parallel. -/
theorem parallelLines_of_bounded (hγ : Isometry γ) (hσ : Isometry σ)
    (h : ∃ C, ∀ t, dist (γ t) (σ t) ≤ C) : ParallelLines γ σ := by
  obtain ⟨a, c, hc, h⟩ := exists_dist_sq_eq_of_bounded hγ hσ h
  exact ⟨hγ, hσ, 1, a, c, .inl rfl, hc, by simpa using h⟩

/-! ### The strip between two parallel lines -/

section Strip

variable {c : ℝ} {τ : ℝ → ℝ → X}

/-- The upper bound for the distances in the strip. -/
private theorem dist_sq_strip_le (hc : ∀ s t, dist (γ s) (σ t) ^ 2 = (s - t) ^ 2 + c)
    (hγ : Isometry γ) (hσ : Isometry σ) (hτ : ∀ t, IsGeodesicSegment (τ t) (γ t) (σ t)) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (s t : ℝ) :
    dist (τ s u) (τ t v) ^ 2 ≤ (s - t) ^ 2 + c * (u - v) ^ 2 := by
  have h1 := (hτ s).dist_sq_le (γ t) hu
  have h2 := (hτ s).dist_sq_le (σ t) hu
  have h3 := (hτ t).dist_sq_le (τ s u) hv
  have h0 (t : ℝ) : dist (γ t) (σ t) ^ 2 = c := by rw [hc, sub_self]; ring
  rw [h0, hγ.dist_eq, hc, Real.dist_eq, sq_abs] at h1
  rw [h0, dist_comm (σ t) (γ s), hσ.dist_eq, hc, Real.dist_eq, sq_abs] at h2
  rw [h0, dist_comm _ (γ t), dist_comm _ (σ t)] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hv.2)
  have h5 := mul_le_mul_of_nonneg_left h2 hv.1
  linear_combination h3 + h4 + h5

/-- The curves in the strip at a fixed distance from the boundary are lines. -/
private theorem isometry_strip (hc : ∀ s t, dist (γ s) (σ t) ^ 2 = (s - t) ^ 2 + c)
    (hγ : Isometry γ) (hσ : Isometry σ) (hτ : ∀ t, IsGeodesicSegment (τ t) (γ t) (σ t)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : Isometry fun t => τ t u := by
  refine Isometry.of_dist_eq fun s t => ?_
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s]
    exact this t s (le_of_not_ge hst)
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun ε hε => ?_)
  · refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    refine (dist_sq_strip_le hc hγ hσ hτ hu hu s t).trans_eq ?_
    rw [Real.dist_eq, sq_abs]
    ring
  · obtain ⟨T, hT⟩ := exists_le_add_of_sq_le (c * u ^ 2) (half_pos hε)
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    set r := max 0 (max (T - s) (T + t))
    have hr0 : 0 ≤ r := le_max_left _ _
    have hr1 : T - s ≤ r := (le_max_left _ _).trans (le_max_right _ _)
    have hr2 : T + t ≤ r := (le_max_right _ _).trans (le_max_right _ _)
    have h1 := hT (r + s) (by linarith) (dist (γ (-r)) (τ s u)) (by
      have := dist_sq_strip_le hc hγ hσ hτ h0 hu (-r) s
      rw [(hτ _).source] at this
      linear_combination this)
    have h2 := hT (r - t) (by linarith) (dist (τ t u) (γ r)) (by
      have := dist_sq_strip_le hc hγ hσ hτ hu h0 t r
      rw [(hτ _).source] at this
      linear_combination this)
    have h3 := dist_triangle4 (γ (-r)) (τ s u) (τ t u) (γ r)
    rw [hγ.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)] at h3
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith

/-- The distances in the strip. -/
private theorem dist_sq_strip (hc : ∀ s t, dist (γ s) (σ t) ^ 2 = (s - t) ^ 2 + c)
    (hγ : Isometry γ) (hσ : Isometry σ) (hτ : ∀ t, IsGeodesicSegment (τ t) (γ t) (σ t)) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (s t : ℝ) :
    dist (τ s u) (τ t v) ^ 2 = (s - t) ^ 2 + c * (u - v) ^ 2 := by
  have h0 (t : ℝ) : dist (τ t u) (τ t v) ^ 2 = c * (u - v) ^ 2 := by
    rw [(hτ t).dist_eq u hu v hv, mul_pow, sq_abs, hc]
    ring
  obtain ⟨a, c', -, h⟩ := exists_dist_sq_eq_of_bounded (isometry_strip hc hγ hσ hτ hu)
    (isometry_strip hc hγ hσ hτ hv) ⟨√(c * (u - v) ^ 2), fun t => Real.le_sqrt_of_sq_le (h0 t).le⟩
  have h1 := h 0 0
  rw [h0] at h1
  have h2 : 2 * a = 0 := by
    refine eq_zero_of_forall_affine_nonneg (c := 0) fun r => ?_
    have h3 := dist_sq_strip_le hc hγ hσ hτ hu hv r 0
    rw [h] at h3
    linear_combination h3 + h1
  rw [h, h1]
  linear_combination (-(s - t)) * h2

/-- The strip between two lines whose points have the distances of two parallel lines in the
Euclidean plane. -/
theorem exists_flatStrip_of_dist_sq {w : ℝ} (hw : 0 ≤ w) (hγ : Isometry γ) (hσ : Isometry σ)
    (h : ∀ s t, dist (γ s) (σ t) ^ 2 = (s - t) ^ 2 + w ^ 2) :
    ∃ Φ : WithLp 2 (ℝ × Icc 0 w) → X, Isometry Φ ∧ IsGeodConvex (range Φ) ∧
      (∀ t, Φ (WithLp.toLp 2 (t, ⟨0, left_mem_Icc.2 hw⟩)) = γ t) ∧
      ∀ t, Φ (WithLp.toLp 2 (t, ⟨w, right_mem_Icc.2 hw⟩)) = σ t := by
  choose τ hτ using fun t => IsGeodesicSpace.exists_isGeodesicSegment (γ t) (σ t)
  have hmem (v : Icc 0 w) : v.1 / w ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg v.2.1 hw, div_le_one_of_le₀ v.2.2 hw⟩
  have hiso : Isometry fun x : WithLp 2 (ℝ × Icc 0 w) => τ x.fst (x.snd.1 / w) :=
    Isometry.of_dist_eq fun x y => by
      refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
      rw [dist_sq_strip h hγ hσ hτ (hmem _) (hmem _), prod_dist_sq, Subtype.dist_eq, Real.dist_eq,
        Real.dist_eq, sq_abs, sq_abs, ← mul_pow, mul_sub]
      rcases hw.eq_or_lt with rfl | hw'
      · have e (v : Icc (0 : ℝ) 0) : v.1 = 0 := le_antisymm v.2.2 v.2.1
        rw [e, e]
        ring
      · rw [mul_div_cancel₀ _ hw'.ne', mul_div_cancel₀ _ hw'.ne']
  have := isGeodesicSpace_Icc 0 w
  have := isGeodesicSpace_prod (A := ℝ) (Y := Icc 0 w)
  refine ⟨_, hiso, isGeodConvex_range hiso, fun t => ?_, fun t => ?_⟩
  · change τ t (0 / w) = γ t
    rw [zero_div, (hτ t).source]
  · change τ t (w / w) = σ t
    rcases hw.eq_or_lt with rfl | hw'
    · rw [div_zero, (hτ t).source]
      exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [h]; ring))
    · rw [div_self hw'.ne', (hτ t).target]

/-- **The flat strip theorem** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Theorem 9.2.29). Let `γ` and `σ` be lines in a CAT(0) space such that the distance of `γ t`
and `σ t` is bounded. Then there are a number `w ≥ 0` and an isometry `Φ` from the strip `ℝ × [0,
w]` with the Euclidean metric onto a convex set, such that `Φ (t, 0) = γ t` and `Φ (t, w) = σ (t +
a)` for some `a`. For `w = 0` the two lines coincide. -/
theorem exists_flatStrip (hγ : Isometry γ) (hσ : Isometry σ) (h : ∃ C, ∀ t, dist (γ t) (σ t) ≤ C) :
    ∃ (w : ℝ) (hw : 0 ≤ w) (a : ℝ) (Φ : WithLp 2 (ℝ × Icc 0 w) → X),
      Isometry Φ ∧ IsGeodConvex (range Φ) ∧
      (∀ t, Φ (WithLp.toLp 2 (t, ⟨0, left_mem_Icc.2 hw⟩)) = γ t) ∧
      ∀ t, Φ (WithLp.toLp 2 (t, ⟨w, right_mem_Icc.2 hw⟩)) = σ (t + a) := by
  obtain ⟨a, c, hc, h⟩ := exists_dist_sq_eq_of_bounded hγ hσ h
  have hσ' : Isometry fun t => σ (t + -a) := hσ.comp (IsometryEquiv.addRight (-a)).isometry
  exact ⟨√c, Real.sqrt_nonneg c, -a, exists_flatStrip_of_dist_sq (Real.sqrt_nonneg c) hγ hσ'
    fun s t => by rw [h, Real.sq_sqrt hc, neg_add_cancel_right]⟩

end Strip

end TopComb.FlatStrips
