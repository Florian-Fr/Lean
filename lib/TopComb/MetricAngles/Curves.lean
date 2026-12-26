module

public import TopComb.LengthSpaces.Angles
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue

/-!
# Angles between curves

Let `γ` and `η` be curves with the same starting point `γ 0 = η 0`. The angle between them
(`HasAngle`) and the upper angle (`upperAngle`) are defined in `TopComb.LengthSpaces.Angles` by the
Euclidean comparison angles of the points `γ s` and `η t` as `s, t → 0+`. This file contains the
properties that hold for all curves, not only for shortest paths.

* `upperAngle_congr`, `upperAngle_comp_mul`, `upperAngle_isometry`: the upper angle depends only on
  the curves near the starting point, does not change if a parameter is multiplied by a positive
  number, and is preserved by isometries and dilations. The same holds for `HasAngle`.
* `upperAngle_triangle`: **the triangle inequality for upper angles of curves**. The two outer
  curves are continuous at `0`, the middle one is continuous near `0` and not constant near `0`.
* `upperAngle_eq_of_upperAngle_eq_zero`: two curves with upper angle zero have the same upper angle
  with every third curve.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Sections 3.6.5 and 3.6.6.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.MetricAngles

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {γ γ' η η' σ : ℝ → X} {θ κ : ℝ}

/-! ### Comparison angles of curves -/

/-- The distances between a common starting point and two points of curves are the sides of a
Euclidean triangle. -/
theorem isModelTriangle_curves (h0 : γ 0 = η 0) (s t : ℝ) :
    IsModelTriangle 0 (dist (γ 0) (γ s)) (dist (η 0) (η t)) (dist (γ s) (η t)) := by
  refine .of_nonpos le_rfl ?_ ?_ ?_
  · rw [h0]; exact dist_triangle_right _ _ _
  · rw [h0]; exact dist_triangle _ _ _
  · rw [h0]; exact dist_triangle_left _ _ _

theorem compAngleAt_of_dist_eq_zero_left {q : ℝ × ℝ} (h : dist (γ 0) (γ q.1) = 0) :
    compAngleAt κ γ η q = 0 := by
  rw [compAngleAt, compAngle, compHav_of_sn_eq_zero_left (by rw [h, curvatureSine_zero_right])]
  simp

theorem compAngleAt_of_dist_eq_zero_right {q : ℝ × ℝ} (h : dist (η 0) (η q.2) = 0) :
    compAngleAt κ γ η q = 0 := by
  rw [← compAngleAt_swap]
  exact compAngleAt_of_dist_eq_zero_left h

/-- The comparison angle at the same parameter of one curve is zero. -/
theorem compAngleAt_diag (γ : ℝ → X) (t : ℝ) : compAngleAt 0 γ γ (t, t) = 0 := by
  rcases (dist_nonneg (x := γ 0) (y := γ t)).eq_or_lt with h | h
  · exact compAngleAt_of_dist_eq_zero_left h.symm
  · refine le_antisymm ?_ (compAngleAt_nonneg _ _ _ _)
    rw [compAngleAt, compAngle_zero_le_iff (isModelTriangle_curves rfl t t) h h
      ⟨le_rfl, pi_pos.le⟩, dist_self, cos_zero]
    exact le_of_eq (by ring)

theorem isBoundedUnder_le_compAngleAt {l : Filter (ℝ × ℝ)} :
    IsBoundedUnder (· ≤ ·) l (compAngleAt κ γ η) := isBoundedUnder_of ⟨π, compAngleAt_le_pi κ γ η⟩

theorem isBoundedUnder_ge_compAngleAt {l : Filter (ℝ × ℝ)} :
    IsBoundedUnder (· ≥ ·) l (compAngleAt κ γ η) :=
  isBoundedUnder_of ⟨0, compAngleAt_nonneg κ γ η⟩

/-- The angle exists and is zero if and only if the upper angle is zero. -/
theorem hasAngle_zero_iff : HasAngle γ η 0 ↔ upperAngle γ η = 0 := by
  refine ⟨HasAngle.upperAngle_eq, fun h => ?_⟩
  refine tendsto_order.2 ⟨fun c hc => .of_forall fun q => hc.trans_le (compAngleAt_nonneg _ _ _ _),
    fun c hc => ?_⟩
  exact eventually_lt_of_limsup_lt (show upperAngle γ η < c by rwa [h])
    isBoundedUnder_le_compAngleAt

/-- For the existence of the angle it is enough to bound the comparison angles from below. -/
theorem hasAngle_upperAngle_of_eventually
    (h : ∀ c < upperAngle γ η, ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), c < compAngleAt 0 γ η q) :
    HasAngle γ η (upperAngle γ η) :=
  tendsto_order.2 ⟨h, fun _ hc => eventually_lt_of_limsup_lt hc isBoundedUnder_le_compAngleAt⟩

/-! ### Dependence on the curves -/

/-- The comparison angles depend only on the curves near the starting point. -/
theorem compAngleAt_eventuallyEq (h0 : γ 0 = γ' 0) (h : γ =ᶠ[𝓝[>] 0] γ') (h0' : η 0 = η' 0)
    (h' : η =ᶠ[𝓝[>] 0] η') :
    compAngleAt κ γ η =ᶠ[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] compAngleAt κ γ' η' := by
  filter_upwards [prod_mem_prod h h'] with q hq
  have h1 : γ q.1 = γ' q.1 := hq.1
  have h2 : η q.2 = η' q.2 := hq.2
  simp only [compAngleAt, h0, h0', h1, h2]

theorem upperAngle_congr (h0 : γ 0 = γ' 0) (h : γ =ᶠ[𝓝[>] 0] γ') (h0' : η 0 = η' 0)
    (h' : η =ᶠ[𝓝[>] 0] η') : upperAngle γ η = upperAngle γ' η' :=
  limsup_congr (compAngleAt_eventuallyEq h0 h h0' h')

theorem hasAngle_congr (h0 : γ 0 = γ' 0) (h : γ =ᶠ[𝓝[>] 0] γ') (h0' : η 0 = η' 0)
    (h' : η =ᶠ[𝓝[>] 0] η') : HasAngle γ η θ ↔ HasAngle γ' η' θ :=
  tendsto_congr' (compAngleAt_eventuallyEq h0 h h0' h')

private theorem map_mul_nhdsGT {c : ℝ} (hc : 0 < c) : map (c * ·) (𝓝[>] (0 : ℝ)) = 𝓝[>] 0 := by
  have key {d : ℝ} (hd : 0 < d) : Tendsto (d * ·) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_const_mul d).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hd ht
  refine le_antisymm (key hc) ?_
  calc 𝓝[>] (0 : ℝ) = map (c * ·) (map (c⁻¹ * ·) (𝓝[>] 0)) := by
        rw [map_map]
        conv_lhs => rw [← map_id (f := 𝓝[>] (0 : ℝ))]
        refine congrFun (congrArg map (funext fun t => ?_)) _
        simp [hc.ne']
    _ ≤ _ := map_mono (key (inv_pos.2 hc))

private theorem map_compAngleAt_comp_mul {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    map (compAngleAt κ (fun t => γ (c * t)) fun t => η (d * t)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) =
      map (compAngleAt κ γ η) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := by
  have h : map (Prod.map (c * ·) (d * ·)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) =
      𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) := by
    rw [← prod_map_map_eq', map_mul_nhdsGT hc, map_mul_nhdsGT hd]
  conv_rhs => rw [← h, map_map]
  refine congrFun (congrArg map (funext fun q => ?_)) _
  simp [compAngleAt]

/-- The upper angle does not change if the parameters are multiplied by positive numbers. -/
theorem upperAngle_comp_mul {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (upperAngle (fun t => γ (c * t)) fun t => η (d * t)) = upperAngle γ η := by
  rw [upperAngle, upperAngle, limsup, limsup, map_compAngleAt_comp_mul hc hd]

/-- The angle does not change if the parameters are multiplied by positive numbers. -/
theorem hasAngle_comp_mul_iff {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (HasAngle (fun t => γ (c * t)) (fun t => η (d * t)) θ) ↔ HasAngle γ η θ := by
  rw [HasAngle, HasAngle, Tendsto, Tendsto, map_compAngleAt_comp_mul hc hd]

/-- A map that multiplies all distances by `l > 0` preserves Euclidean comparison angles. -/
theorem compAngleAt_dilation {f : X → Y} {l : ℝ} (hl : 0 < l)
    (hf : ∀ x y, dist (f x) (f y) = l * dist x y) (γ η : ℝ → X) :
    compAngleAt 0 (f ∘ γ) (f ∘ η) = compAngleAt 0 γ η := by
  funext q
  simp only [compAngleAt, Function.comp_apply, hf]
  simpa only [zero_div] using compAngle_div_sq_mul hl.ne' 0 (dist (γ 0) (γ q.1))
    (dist (η 0) (η q.2)) (dist (γ q.1) (η q.2))

/-- Dilations preserve upper angles. -/
theorem upperAngle_dilation {f : X → Y} {l : ℝ} (hl : 0 < l)
    (hf : ∀ x y, dist (f x) (f y) = l * dist x y) (γ η : ℝ → X) :
    upperAngle (f ∘ γ) (f ∘ η) = upperAngle γ η := by
  rw [upperAngle, upperAngle, compAngleAt_dilation hl hf]

/-- Dilations preserve angles. -/
theorem hasAngle_dilation_iff {f : X → Y} {l : ℝ} (hl : 0 < l)
    (hf : ∀ x y, dist (f x) (f y) = l * dist x y) :
    HasAngle (f ∘ γ) (f ∘ η) θ ↔ HasAngle γ η θ := by
  rw [HasAngle, HasAngle, compAngleAt_dilation hl hf]

/-- Isometric maps preserve upper angles. -/
theorem upperAngle_isometry {f : X → Y} (hf : Isometry f) (γ η : ℝ → X) :
    upperAngle (f ∘ γ) (f ∘ η) = upperAngle γ η :=
  upperAngle_dilation one_pos (fun x y => by rw [hf.dist_eq, one_mul]) γ η

/-- Isometric maps preserve angles. -/
theorem hasAngle_isometry_iff {f : X → Y} (hf : Isometry f) :
    HasAngle (f ∘ γ) (f ∘ η) θ ↔ HasAngle γ η θ :=
  hasAngle_dilation_iff one_pos fun x y => by rw [hf.dist_eq, one_mul]

/-! ### The triangle inequality -/

/-- Two Euclidean triangles with a common side `t` and angles `θ₁`, `θ₂` form a triangle with the
angle `θ₁ + θ₂`. The side `t` is the segment from the vertex to the opposite side. -/
private theorem exists_common_side {a c θ₁ θ₂ : ℝ} (ha : 0 < a) (hc : 0 < c) (h₁ : 0 < θ₁)
    (h₂ : 0 < θ₂) (h : θ₁ + θ₂ < π) : ∃ t p q : ℝ, 0 < t ∧ t ≤ max a c ∧ 0 ≤ p ∧ 0 ≤ q ∧
      p ^ 2 = a ^ 2 + t ^ 2 - 2 * a * t * cos θ₁ ∧ q ^ 2 = t ^ 2 + c ^ 2 - 2 * t * c * cos θ₂ ∧
      (p + q) ^ 2 = a ^ 2 + c ^ 2 - 2 * a * c * cos (θ₁ + θ₂) := by
  have s1 := sin_pos_of_pos_of_lt_pi h₁ (by linarith)
  have s2 := sin_pos_of_pos_of_lt_pi h₂ (by linarith)
  have s3 := sin_pos_of_pos_of_lt_pi (add_pos h₁ h₂) h
  have t1 := sin_sq_add_cos_sq θ₁
  have t2 := sin_sq_add_cos_sq θ₂
  have hN : 0 < a * sin θ₁ + c * sin θ₂ := by positivity
  have hD : 0 ≤ a ^ 2 + c ^ 2 - 2 * a * c * cos (θ₁ + θ₂) := by
    nlinarith [sq_nonneg (a - c), cos_le_one (θ₁ + θ₂), mul_pos ha hc]
  have hD2 := sq_sqrt hD
  set D := √(a ^ 2 + c ^ 2 - 2 * a * c * cos (θ₁ + θ₂))
  have hD0 : 0 ≤ D := sqrt_nonneg _
  refine ⟨a * c * sin (θ₁ + θ₂) / (a * sin θ₁ + c * sin θ₂),
    a * sin θ₁ * D / (a * sin θ₁ + c * sin θ₂), c * sin θ₂ * D / (a * sin θ₁ + c * sin θ₂),
    by positivity, ?_, by positivity, by positivity, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hN]
    have h3 : sin (θ₁ + θ₂) ≤ sin θ₁ + sin θ₂ := by
      rw [sin_add]
      nlinarith [cos_le_one θ₁, cos_le_one θ₂]
    have h4 : a * c = max a c * min a c := (max_mul_min a c).symm
    have h5 : min a c * (sin θ₁ + sin θ₂) ≤ a * sin θ₁ + c * sin θ₂ := by
      nlinarith [min_le_left a c, min_le_right a c]
    have h6 : 0 < min a c := lt_min ha hc
    have h7 : 0 < max a c := lt_max_of_lt_left ha
    rw [h4, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h3 h6.le).trans h5) h7.le
  · field_simp
    rw [hD2, cos_add, sin_add]
    linear_combination c ^ 2 * (sin θ₂ ^ 2 * t1 - sin θ₁ ^ 2 * t2) +
      2 * a * c * sin θ₁ * sin θ₂ * t1
  · field_simp
    rw [hD2, cos_add, sin_add]
    linear_combination a ^ 2 * (sin θ₁ ^ 2 * t2 - sin θ₂ ^ 2 * t1) +
      2 * a * c * sin θ₁ * sin θ₂ * t2
  · rw [← add_div, ← add_mul, mul_div_cancel_left₀ _ hN.ne', hD2]

private theorem tendsto_dist_start (hγ : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0))) :
    Tendsto (fun t => dist (γ 0) (γ t)) (𝓝[>] 0) (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := γ 0)).dist hγ

/-- **The triangle inequality for upper angles of curves** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Theorem 3.6.34 and Proposition 3.6.37). The curves `γ`, `η`, `σ`
start at the same point; `γ` and `σ` are continuous at `0`, and `η` is continuous on an interval
`[0, ε]` and is not constant near `0`. -/
theorem upperAngle_triangle (hγ : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)))
    (hσ : Tendsto σ (𝓝[>] 0) (𝓝 (σ 0))) {ε : ℝ} (hε : 0 < ε) (hη : ContinuousOn η (Icc 0 ε))
    (hη' : ∃ᶠ t in 𝓝[>] (0 : ℝ), 0 < dist (η 0) (η t)) (h₁ : γ 0 = η 0) (h₂ : η 0 = σ 0) :
    upperAngle γ σ ≤ upperAngle γ η + upperAngle η σ := by
  by_contra! hlt
  obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ > 0, upperAngle γ η + ρ + (upperAngle η σ + ρ) < upperAngle γ σ :=
    ⟨(upperAngle γ σ - (upperAngle γ η + upperAngle η σ)) / 4, by linarith, by linarith⟩
  set θ₁ := upperAngle γ η + ρ
  set θ₂ := upperAngle η σ + ρ
  have hθ₁ : 0 < θ₁ := add_pos_of_nonneg_of_pos (upperAngle_nonneg _ _) hρ
  have hθ₂ : 0 < θ₂ := add_pos_of_nonneg_of_pos (upperAngle_nonneg _ _) hρ
  have hπ : θ₁ + θ₂ < π := hρ'.trans_le (upperAngle_le_pi _ _)
  obtain ⟨δ₁, hδ₁, e1⟩ := eventually_prod_nhdsGT.1 (eventually_lt_of_limsup_lt
    (lt_add_of_pos_right (upperAngle γ η) hρ) isBoundedUnder_le_compAngleAt)
  obtain ⟨δ₂, hδ₂, e2⟩ := eventually_prod_nhdsGT.1 (eventually_lt_of_limsup_lt
    (lt_add_of_pos_right (upperAngle η σ) hρ) isBoundedUnder_le_compAngleAt)
  have hfreq := frequently_lt_of_lt_limsup
    (isBoundedUnder_ge_compAngleAt (κ := 0) (γ := γ) (η := σ)).isCoboundedUnder_le hρ'
  -- a parameter `δ` such that the distances up to `dist (η 0) (η δ)` are attained in `(0, δ]`
  obtain ⟨δ, hδη, hδ⟩ := (hη'.and_eventually
    (Ioo_mem_nhdsGT (show 0 < min ε (min δ₁ δ₂) by positivity))).exists
  obtain ⟨hδε, hδ1, hδ2⟩ : δ ≤ ε ∧ δ < δ₁ ∧ δ < δ₂ :=
    ⟨(lt_min_iff.1 hδ.2).1.le, (lt_min_iff.1 (lt_min_iff.1 hδ.2).2).1,
      (lt_min_iff.1 (lt_min_iff.1 hδ.2).2).2⟩
  obtain ⟨⟨s, u⟩, hq, ⟨hs, hsr⟩, hu, hur⟩ := (hfreq.and_eventually (prod_mem_prod
    (inter_mem (Ioo_mem_nhdsGT hδ₁) ((tendsto_order.1 (tendsto_dist_start hγ)).2 _ hδη))
    (inter_mem (Ioo_mem_nhdsGT hδ₂) ((tendsto_order.1 (tendsto_dist_start hσ)).2 _ hδη)))).exists
  simp only [mem_ofPred_eq] at hsr hur
  have ha : 0 < dist (γ 0) (γ s) := dist_nonneg.lt_of_ne' fun h => by
    rw [compAngleAt_of_dist_eq_zero_left h] at hq; linarith
  have hc : 0 < dist (σ 0) (σ u) := dist_nonneg.lt_of_ne' fun h => by
    rw [compAngleAt_of_dist_eq_zero_right h] at hq; linarith
  obtain ⟨r, p, q, hr0, hrm, hp, hq', hpe, hqe, hpq⟩ := exists_common_side ha hc hθ₁ hθ₂ hπ
  -- the point of the middle curve at the distance `r`
  have hcont : ContinuousOn (fun t => dist (η 0) (η t)) (Icc 0 δ) :=
    (continuous_const.dist continuous_id).comp_continuousOn (hη.mono (Icc_subset_Icc_right hδε))
  obtain ⟨t, ht, htr⟩ : ∃ t ∈ Icc 0 δ, dist (η 0) (η t) = r :=
    intermediate_value_Icc hδ.1.le hcont ⟨by simpa only [dist_self] using hr0.le, hrm.trans (max_le
      hsr.le hur.le)⟩
  have ht0 : 0 < t := ht.1.lt_of_ne fun h => by rw [← h, dist_self] at htr; linarith
  have f1 : dist (γ s) (η t) ≤ p := by
    have h := (e1 s hs t ⟨ht0, ht.2.trans_lt hδ1⟩).le
    have hm := isModelTriangle_curves h₁ s t
    rw [compAngleAt] at h
    simp only [htr] at h hm
    rw [compAngle_zero_le_iff hm ha hr0 ⟨hθ₁.le, by linarith⟩, ← hpe] at h
    exact le_of_sq_le_sq h hp
  have f2 : dist (η t) (σ u) ≤ q := by
    have h := (e2 t ⟨ht0, ht.2.trans_lt hδ2⟩ u hu).le
    have hm := isModelTriangle_curves h₂ t u
    rw [compAngleAt] at h
    simp only [htr] at h hm
    rw [compAngle_zero_le_iff hm hr0 hc ⟨hθ₂.le, by linarith⟩, ← hqe] at h
    exact le_of_sq_le_sq h hq'
  refine hq.not_ge ?_
  rw [compAngleAt, compAngle_zero_le_iff (isModelTriangle_curves (h₁.trans h₂) s u) ha hc
    ⟨by linarith, hπ.le⟩, ← hpq]
  exact pow_le_pow_left₀ dist_nonneg ((dist_triangle _ (η t) _).trans (add_le_add f1 f2)) 2

/-- **Curves with upper angle zero** have the same upper angles with every third curve (a form of
D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 3.6.37 (2); the
angle with the third curve need not exist for both curves). -/
theorem upperAngle_eq_of_upperAngle_eq_zero {ε : ℝ} (hε : 0 < ε) (hγ : ContinuousOn γ (Icc 0 ε))
    (hγ' : ∃ᶠ t in 𝓝[>] (0 : ℝ), 0 < dist (γ 0) (γ t)) (hη : ContinuousOn η (Icc 0 ε))
    (hη' : ∃ᶠ t in 𝓝[>] (0 : ℝ), 0 < dist (η 0) (η t)) (hσ : Tendsto σ (𝓝[>] 0) (𝓝 (σ 0)))
    (h₁ : γ 0 = η 0) (h₂ : η 0 = σ 0) (h : upperAngle γ η = 0) :
    upperAngle γ σ = upperAngle η σ := by
  have hc {ζ : ℝ → X} (hζ : ContinuousOn ζ (Icc 0 ε)) : Tendsto ζ (𝓝[>] 0) (𝓝 (ζ 0)) :=
    (hζ 0 (left_mem_Icc.2 hε.le)).mono_left (nhdsWithin_le_of_mem
      (mem_of_superset (Ioc_mem_nhdsGT hε) Ioc_subset_Icc_self))
  refine le_antisymm ?_ ?_
  · simpa [h] using upperAngle_triangle (hc hγ) hσ hε hη hη' h₁ h₂
  · simpa [upperAngle_comm η γ, h] using
      upperAngle_triangle (hc hη) hσ hε hγ hγ' h₁.symm (h₁.trans h₂)

end TopComb.MetricAngles
