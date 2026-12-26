module

public import TopComb.HadamardSpaces.DistanceFunctions
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Asymptotic rays and the ideal boundary

A ray in a metric space `X` is an isometric embedding `ℝ≥0 → X`, and a line is an isometric
embedding `ℝ → X`. Two rays, or two lines, are asymptotic (parallel) if the distance of the points
with the same parameter is bounded: `AtBoundedDist γ σ`.

* `atBoundedDist_iff_hausdorffEDist`: two rays in a metric space are asymptotic if and only if their
  images have finite Hausdorff distance. For lines this holds up to a change of the orientation of
  one of them (`hausdorffEDist_range_ne_top_iff_of_lines`).
* `dist_ray_antitone`: in a CAT(0) space the distance between two asymptotic rays does not increase.
* `existsUnique_ray`: in a complete CAT(0) space there is exactly one ray from a given point that is
  asymptotic to a given ray. The space need not be locally compact.
* `IdealBoundary X`: the set of classes of asymptotic rays; `idealRay p ξ` is the ray from `p` in
  the class `ξ`, and `rayEquivIdealBoundary p` the bijection of the rays from `p` with the ideal
  boundary.

For the existence of the ray one joins `p` with the points `γ n` of the given ray by geodesics
`σ n`, parametrized such that `σ n` reaches `γ n` at the time `n`. The CAT(0) inequality shows that
at the time `m ≤ n` the geodesic `σ n` has distance at most `√(4 m D + D²)` from `γ m`, where
`D = d(p, γ 0)`; so at a fixed time `s` the points `σ n s` form a Cauchy sequence.

Compare Section 9.2.4 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001).
-/

@[expose] public section

open Set Filter Metric TauCeti TopComb.LengthSpaces
open scoped Topology NNReal

namespace TopComb.HadamardSpaces

/-! ### Curves at bounded distance -/

section Bounded

variable {T X : Type*} [PseudoMetricSpace X] {γ σ τ : T → X}

/-- Two curves are **at bounded distance**: the distance of the points with the same parameter is
bounded. Rays and lines with this property are called asymptotic or parallel (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 9.2.26). -/
def AtBoundedDist (γ σ : T → X) : Prop := ∃ C : ℝ, ∀ t, dist (γ t) (σ t) ≤ C

theorem AtBoundedDist.refl (γ : T → X) : AtBoundedDist γ γ := ⟨0, fun _ => (dist_self _).le⟩

theorem AtBoundedDist.symm (h : AtBoundedDist γ σ) : AtBoundedDist σ γ :=
  h.imp fun _ hC t => (dist_comm _ _).trans_le (hC t)

theorem AtBoundedDist.trans (h : AtBoundedDist γ σ) (h' : AtBoundedDist σ τ) :
    AtBoundedDist γ τ := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := h'
  exact ⟨C + D, fun t => (dist_triangle _ _ _).trans (add_le_add (hC t) (hD t))⟩

/-- Two curves are at bounded distance if and only if their uniform distance is finite. -/
theorem atBoundedDist_iff_iSup : AtBoundedDist γ σ ↔ ⨆ t, edist (γ t) (σ t) ≠ ⊤ := by
  refine ⟨fun ⟨C, hC⟩ => ?_, fun h => ⟨(⨆ t, edist (γ t) (σ t)).toReal, fun t => ?_⟩⟩
  · refine ne_top_of_le_ne_top (b := ENNReal.ofReal C) ENNReal.ofReal_ne_top (iSup_le fun t => ?_)
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hC t)
  · rw [dist_edist]
    exact ENNReal.toReal_mono h (le_iSup (fun t => edist (γ t) (σ t)) t)

theorem atBoundedDist_comp_isometry {Y : Type*} [PseudoMetricSpace Y] {i : X → Y}
    (hi : Isometry i) : AtBoundedDist (i ∘ γ) (i ∘ σ) ↔ AtBoundedDist γ σ := by
  simp only [AtBoundedDist, Function.comp_apply, hi.dist_eq]

/-- Curves at bounded distance have images at finite Hausdorff distance. -/
theorem AtBoundedDist.hausdorffEDist_ne_top (h : AtBoundedDist γ σ) :
    hausdorffEDist (range γ) (range σ) ≠ ⊤ := by
  have h' := atBoundedDist_iff_iSup.1 h
  refine ne_top_of_le_ne_top h' (hausdorffEDist_le_of_mem_edist ?_ ?_)
  · rintro _ ⟨t, rfl⟩
    exact ⟨σ t, mem_range_self t, le_iSup (fun t => edist (γ t) (σ t)) t⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨γ t, mem_range_self t, edist_comm (σ t) (γ t) ▸ le_iSup (fun t => edist (γ t) (σ t)) t⟩

/-- If the Hausdorff distance of the images is finite, then every point of one curve is at bounded
distance from a point of the other one. -/
private theorem exists_param (h : hausdorffEDist (range γ) (range σ) ≠ ⊤) :
    ∃ r : ℝ, ∀ t, ∃ s, dist (γ t) (σ s) ≤ r := by
  refine ⟨(hausdorffEDist (range γ) (range σ)).toReal + 1, fun t => ?_⟩
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := exists_edist_lt_of_hausdorffEDist_lt (mem_range_self t)
    (ENNReal.lt_add_right h one_ne_zero)
  refine ⟨s, ?_⟩
  rw [dist_edist, ← ENNReal.toReal_one, ← ENNReal.toReal_add h ENNReal.one_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h, ENNReal.one_ne_top⟩) hs.le

/-- **Rays are asymptotic if and only if their Hausdorff distance is finite** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 9.2.27). This holds in every metric space.
-/
theorem atBoundedDist_iff_hausdorffEDist {γ σ : ℝ≥0 → X} (hγ : Isometry γ) (hσ : Isometry σ) :
    AtBoundedDist γ σ ↔ hausdorffEDist (range γ) (range σ) ≠ ⊤ := by
  refine ⟨AtBoundedDist.hausdorffEDist_ne_top, fun h => ?_⟩
  obtain ⟨r, hr⟩ := exists_param h
  refine ⟨2 * r + dist (γ 0) (σ 0), fun t => ?_⟩
  obtain ⟨s, hs⟩ := hr t
  have h1 : dist (γ t) (γ 0) = t := by rw [hγ.dist_eq, NNReal.dist_eq]; simp
  have h2 : dist (σ s) (σ 0) = s := by rw [hσ.dist_eq, NNReal.dist_eq]; simp
  have h3 : dist (σ s) (σ t) = |(s : ℝ) - t| := by rw [hσ.dist_eq, NNReal.dist_eq]
  have h4 : |(s : ℝ) - t| ≤ r + dist (γ 0) (σ 0) := by
    rw [abs_le]
    constructor
    · linarith [dist_triangle4 (γ t) (σ s) (σ 0) (γ 0), dist_comm (σ 0) (γ 0)]
    · linarith [dist_triangle4 (σ s) (γ t) (γ 0) (σ 0), dist_comm (σ s) (γ t)]
  linarith [dist_triangle (γ t) (σ s) (σ t)]

/-- **Lines at finite Hausdorff distance are parallel after a choice of the orientation** (D.
Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 9.2.27). This holds in every
metric space. -/
theorem hausdorffEDist_range_ne_top_iff_of_lines {γ σ : ℝ → X} (hγ : Isometry γ)
    (hσ : Isometry σ) : hausdorffEDist (range γ) (range σ) ≠ ⊤ ↔
      AtBoundedDist γ σ ∨ AtBoundedDist γ fun t => σ (-t) := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := exists_param h
    choose s hs using hr
    have hr0 : 0 ≤ r := dist_nonneg.trans (hs 0)
    -- the map `s` preserves distances up to `2 r`
    have key (t u : ℝ) : |(|s t - s u| - |t - u|)| ≤ 2 * r := by
      have h1 : dist (γ t) (γ u) = |t - u| := by rw [hγ.dist_eq, Real.dist_eq]
      have h2 : dist (σ (s t)) (σ (s u)) = |s t - s u| := by rw [hσ.dist_eq, Real.dist_eq]
      rw [abs_le]
      constructor
      · linarith [dist_triangle4 (γ t) (σ (s t)) (σ (s u)) (γ u), hs t, hs u,
          dist_comm (σ (s u)) (γ u)]
      · linarith [dist_triangle4 (σ (s t)) (γ t) (γ u) (σ (s u)), hs t, hs u,
          dist_comm (σ (s t)) (γ t)]
    -- it is therefore close to an isometry of `ℝ`; compare with a point `T` far from `0`
    set T : ℝ := 10 * r + 1 with hT
    have hT0 : 0 < T := by linarith
    have bound (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (h1 : |ε * (s T - s 0) - T| ≤ 2 * r) (t : ℝ) :
        |ε * (s t - s 0) - t| ≤ 4 * r := by
      have k0 := abs_le.1 (key t 0)
      have kT := abs_le.1 (key t T)
      have h1 := abs_le.1 h1
      rw [sub_zero] at k0
      rw [abs_le]
      rcases hε with rfl | rfl <;>
      rcases abs_cases (s t - s 0) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rcases abs_cases t with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      rcases abs_cases (s t - s T) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
      rcases abs_cases (t - T) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
      rw [e1, e2] at k0 <;> rw [e3, e4] at kT <;>
      constructor <;> linarith [k0.1, k0.2, kT.1, kT.2, h1.1, h1.2]
    have hT' := key T 0
    rw [sub_zero, abs_of_pos hT0] at hT'
    -- the distance of `γ t` and `σ (ε t)`
    have fin (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (h1 : |ε * (s T - s 0) - T| ≤ 2 * r) :
        AtBoundedDist γ fun t => σ (ε * t) := by
      refine ⟨r + (4 * r + |s 0|), fun t => (dist_triangle _ (σ (s t)) _).trans
        (add_le_add (hs t) ?_)⟩
      rw [hσ.dist_eq, Real.dist_eq]
      have h2 : |s t - s 0 - ε * t| ≤ 4 * r := by
        rcases hε with rfl | rfl
        · simpa using bound 1 (.inl rfl) h1 t
        · have := bound (-1) (.inr rfl) h1 t
          rwa [show s t - s 0 - -1 * t = -(-1 * (s t - s 0) - t) by ring, abs_neg]
      calc |s t - ε * t| = |(s t - s 0 - ε * t) + s 0| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add h2 le_rfl)
    rcases abs_cases (s T - s 0) with ⟨e, _⟩ | ⟨e, _⟩
    · exact .inl (by simpa using fin 1 (.inl rfl) (by rwa [e, ← one_mul (s T - s 0)] at hT'))
    · refine .inr (by simpa using fin (-1) (.inr rfl) (by rwa [e, ← neg_one_mul] at hT'))
  · rintro (h | h)
    · exact h.hausdorffEDist_ne_top
    · have := h.hausdorffEDist_ne_top
      rwa [show (fun t => σ (-t)) = σ ∘ Neg.neg from rfl, (neg_surjective).range_comp] at this

/-- The line `t ↦ -t` in `ℝ` has the same image as the line `t ↦ t`, but the two lines are not at
bounded distance: the change of the orientation in `hausdorffEDist_range_ne_top_iff_of_lines` is
needed. -/
theorem not_atBoundedDist_neg : ¬ AtBoundedDist (fun t : ℝ => t) fun t => -t := by
  rintro ⟨C, hC⟩
  have h := hC (|C| + 1)
  rw [Real.dist_eq, sub_neg_eq_add, abs_of_pos (by positivity)] at h
  linarith [le_abs_self C, abs_nonneg C]

end Bounded

/-! ### Rays in CAT(0) spaces -/

section Rays

variable {X : Type*} [MetricSpace X]

/-- A ray, as a curve with real parameters, is a geodesic on `[0, ∞)`. -/
theorem isConstSpeedGeodesicOn_ray {γ : ℝ≥0 → X} (hγ : Isometry γ) :
    IsConstSpeedGeodesicOn 1 (fun t => γ t.toNNReal) (Ici 0) :=
  isConstSpeedGeodesicOn_of_dist_eq fun u hu v hv => by
    rw [hγ.dist_eq, NNReal.dist_eq, Real.coe_toNNReal u hu, Real.coe_toNNReal v hv, one_mul]

variable [IsCATZeroSpace X] {γ σ : ℝ≥0 → X}

/-- **The distance between two asymptotic rays does not increase.** -/
theorem dist_ray_antitone (hγ : Isometry γ) (hσ : Isometry σ) (h : AtBoundedDist γ σ) :
    Antitone fun t => dist (γ t) (σ t) := by
  obtain ⟨C, hC⟩ := h
  have h1 := antitoneOn_of_convexOn_of_bddAbove (convexOn_dist_of_isConstSpeedGeodesicOn
    ordConnected_Ici (isConstSpeedGeodesicOn_ray hγ) (isConstSpeedGeodesicOn_ray hσ))
    fun t _ => hC t.toNNReal
  intro s t hst
  simpa using h1 (mem_Ici.2 s.2) (mem_Ici.2 t.2) (NNReal.coe_le_coe.2 hst)

/-- **Asymptotic rays are at most as far from each other as their starting points.** -/
theorem dist_ray_le (hγ : Isometry γ) (hσ : Isometry σ) (h : AtBoundedDist γ σ) (t : ℝ≥0) :
    dist (γ t) (σ t) ≤ dist (γ 0) (σ 0) := dist_ray_antitone hγ hσ h zero_le

/-- **Asymptotic rays with the same starting point are equal.** -/
theorem ray_eq_of_atBoundedDist (hγ : Isometry γ) (hσ : Isometry σ) (h : AtBoundedDist γ σ)
    (h0 : γ 0 = σ 0) : γ = σ := funext fun t =>
  dist_le_zero.1 ((dist_ray_le hγ hσ h t).trans_eq (by rw [h0, dist_self]))

/-- The geodesic from `p` to the point `γ n` of a ray is at the ratio `m / n` close to `γ m`: the
distance is at most `√(4 m D + D²)`, where `D = d(p, γ 0)`. -/
private theorem dist_sq_segment_ray_le (hγ : Isometry γ) {p : X} {m n : ℝ≥0} (hmn : m ≤ n)
    (hn : 0 < n) {τ : ℝ → X} (hτ : IsGeodesicSegment τ p (γ n)) :
    dist (γ m) (τ (m / n)) ^ 2 ≤ 4 * m * dist p (γ 0) + dist p (γ 0) ^ 2 := by
  set D := dist p (γ 0) with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have hn' : (0 : ℝ) < n := NNReal.coe_pos.2 hn
  have hmn' : (m : ℝ) ≤ n := NNReal.coe_le_coe.2 hmn
  have hm0 : (0 : ℝ) ≤ m := m.2
  set l : ℝ := m / n with hl
  have hln : l * n = m := div_mul_cancel₀ _ hn'.ne'
  have hl0 : 0 ≤ l := div_nonneg hm0 hn'.le
  have hl1 : l ≤ 1 := (div_le_one hn').2 hmn'
  have h1 : dist (γ m) (γ 0) = m := by rw [hγ.dist_eq, NNReal.dist_eq]; simp
  have h2 : dist (γ n) (γ 0) = n := by rw [hγ.dist_eq, NNReal.dist_eq]; simp
  have h3 : dist (γ m) (γ n) = n - m := by
    rw [hγ.dist_eq, NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  have h4 : dist (γ m) p ≤ m + D := by
    linarith [dist_triangle (γ m) (γ 0) p, dist_comm p (γ 0)]
  -- the length of the geodesic is between `n - D` and `n + D`
  have h5 : (n : ℝ) ^ 2 - 2 * n * D ≤ dist p (γ n) ^ 2 := by
    have h6 : (n : ℝ) ≤ dist p (γ n) + D := by
      linarith [dist_triangle (γ n) p (γ 0), dist_comm p (γ n)]
    have h7 := pow_le_pow_left₀ hn'.le h6 2
    rcases le_total (n : ℝ) (2 * D) with h8 | h8
    · nlinarith [sq_nonneg (dist p (γ n))]
    · have h9 : (n : ℝ) - D ≤ dist p (γ n) := by linarith
      nlinarith [pow_le_pow_left₀ (by linarith) h9 2]
  have h6 := hτ.dist_sq_le (γ m) ⟨hl0, hl1⟩
  rw [h3] at h6
  have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h4 2) (sub_nonneg.2 hl1)
  have h8 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hl0 (sub_nonneg.2 hl1))
  have h9 : 0 ≤ l * (4 * m * D + D ^ 2) := by positivity
  have e : (1 - l) * (m + D) ^ 2 + l * (n - m) ^ 2 - l * (1 - l) * (n ^ 2 - 2 * n * D) =
      (1 - l) * (4 * m * D + D ^ 2) := by
    rw [← hln]
    ring
  linarith

variable [CompleteSpace X]

/-- **Existence of asymptotic rays**: in a complete CAT(0) space there is for every point `p` and
every ray `γ` a ray from `p` that is asymptotic to `γ`. -/
theorem exists_ray (hγ : Isometry γ) (p : X) :
    ∃ α : ℝ≥0 → X, Isometry α ∧ α 0 = p ∧ AtBoundedDist γ α := by
  set D := dist p (γ 0) with hD
  have hD0 : 0 ≤ D := dist_nonneg
  choose τ hτ using fun n : ℕ => IsGeodesicSpace.exists_isGeodesicSegment p (γ n)
  -- the geodesic from `p` to `γ n`, parametrized on `[0, n]`
  set α : ℕ → ℝ≥0 → X := fun n s => τ n (s / n) with hα
  have hmem {n : ℕ} {s : ℝ≥0} (hs : s ≤ n) (hn : 0 < n) : (s / n : ℝ) ∈ Icc (0 : ℝ) 1 := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs' : (s : ℝ) ≤ n := by exact_mod_cast hs
    exact ⟨div_nonneg s.2 hn'.le, (div_le_one hn').2 hs'⟩
  -- two of these geodesics are close to each other at a fixed time
  have hclose {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) {s : ℝ≥0} (hs : s ≤ m) :
      dist (α m s) (α n s) ≤ s / m * √(4 * m * D + D ^ 2) := by
    have hn := hm.trans_le hmn
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have h1 := dist_sq_segment_ray_le hγ (p := p) (m := m) (n := n) (by exact_mod_cast hmn)
      (by exact_mod_cast hn) (hτ n)
    have h2 : IsGeodesicSegment (fun t => τ n (t * (m / n))) p (τ n (m / n)) := by
      have := (hτ n).comp_lineMap (left_mem_Icc.2 zero_le_one)
        (hmem (s := m) (by exact_mod_cast hmn) hn)
      rw [(hτ n).source] at this
      refine this.congr fun t _ => ?_
      simp [AffineMap.lineMap_apply]
    have h3 := catZero_dist_geodesicSegments_le (hτ m) h2 (hmem hs hm)
    have h4 : (s / m * (m / n) : ℝ) = s / n := by field_simp
    rw [h4] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by simpa using h1))
      (hmem hs hm).1)
  have hzero (s : ℝ≥0) :
      Tendsto (fun m : ℕ => (s : ℝ) / m * √(4 * m * D + D ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => √((s : ℝ) ^ 2 * (4 * D) * (m : ℝ)⁻¹ +
        ((s : ℝ) * D) ^ 2 * ((m : ℝ)⁻¹ * (m : ℝ)⁻¹))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ => ((m : ℝ)⁻¹)) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
      simpa using ((h0.const_mul ((s : ℝ) ^ 2 * (4 * D))).add
        ((h0.mul h0).const_mul (((s : ℝ) * D) ^ 2))).sqrt
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hq : (0 : ℝ) ≤ s / m := div_nonneg s.2 hm'.le
    rw [← Real.sqrt_sq hq, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
  have hcauchy (s : ℝ≥0) : ∃ y, Tendsto (fun n => α n s) atTop (𝓝 y) := by
    obtain ⟨N, hN⟩ := exists_nat_gt s
    have hc : CauchySeq fun n => α (n + N) s := by
      refine cauchySeq_of_le_tendsto_0'
        (fun n : ℕ => (s : ℝ) / (n + N : ℕ) * √(4 * (n + N : ℕ) * D + D ^ 2)) (fun n m hnm => ?_)
        ((tendsto_add_atTop_iff_nat N).2 (hzero s))
      have hN0 : 0 < N := by exact_mod_cast (zero_le (a := s)).trans_lt hN
      exact hclose (by omega) (by omega) (hN.le.trans (by exact_mod_cast Nat.le_add_left N n))
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨y, (tendsto_add_atTop_iff_nat N).1 hy⟩
  choose β hβ using hcauchy
  refine ⟨β, Isometry.of_dist_eq fun s t => ?_, ?_, D, fun s => ?_⟩
  · -- the speed `d(p, γ n) / n` converges to `1`
    have h1 : Tendsto (fun n : ℕ => dist p (γ n) / n) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => D * (n : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_nhds_zero_nat.const_mul D
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h0)
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h2 : dist (γ n) (γ 0) = n := by rw [hγ.dist_eq, NNReal.dist_eq]; simp
      have h3 : |dist p (γ n) - n| ≤ D := by
        rw [abs_le]
        constructor
        · linarith [dist_triangle (γ n) p (γ 0), dist_comm p (γ n)]
        · linarith [dist_triangle p (γ 0) (γ n), dist_comm (γ 0) (γ n)]
      rw [Real.dist_eq, div_sub_one hn'.ne', abs_div, abs_of_pos hn', ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right h3 hn'.le
    have h2 : Tendsto (fun n => dist (α n s) (α n t)) atTop (𝓝 |(s : ℝ) - t|) := by
      have h3 := h1.const_mul |(s : ℝ) - t|
      rw [mul_one] at h3
      refine h3.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (max s t)
      filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      have hnN : (N : ℝ≥0) ≤ n := by exact_mod_cast hn
      rw [hα]
      simp only
      rw [(hτ n).dist_eq _ (hmem ((le_max_left s t).trans (hN.le.trans hnN)) hn0) _
        (hmem ((le_max_right s t).trans (hN.le.trans hnN)) hn0), ← sub_div, abs_div,
        abs_of_pos hn']
      ring
    rw [NNReal.dist_eq]
    exact tendsto_nhds_unique ((hβ s).dist (hβ t)) h2
  · refine tendsto_nhds_unique (hβ 0) (tendsto_const_nhds.congr fun n => ?_)
    simp [hα, (hτ n).source]
  · -- the geodesics stay at distance at most `D` from the ray
    refine le_of_tendsto (tendsto_const_nhds.dist (hβ s)) ?_
    obtain ⟨N, hN⟩ := exists_nat_gt s
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hsn : s ≤ n := hN.le.trans (by exact_mod_cast hn)
    have h1 : IsGeodesicSegment (fun r => γ (r * n).toNNReal) (γ 0) (γ n) := by
      have := isGeodesicSegment_of_dist_eq ordConnected_Ici
        (fun u hu v hv => by
          rw [hγ.dist_eq, NNReal.dist_eq, Real.coe_toNNReal u hu, Real.coe_toNNReal v hv, one_mul])
        (γ := fun t => γ t.toNNReal) (c := 1) (mem_Ici.2 le_rfl) (mem_Ici.2 hn'.le)
      simpa using this
    have h2 := dist_apply_apply_le h1 (hτ n) (hmem hsn hn0)
    rw [dist_self, mul_zero, add_zero, div_mul_cancel₀ _ hn'.ne', Real.toNNReal_coe,
      dist_comm (γ 0) p] at h2
    exact h2.trans (mul_le_of_le_one_left hD0 (by linarith [(hmem hsn hn0).1]))

/-- **Exactly one ray from every point in every class** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Proposition 9.2.28): for every point `p` and every ray `γ` in a complete
CAT(0) space there is exactly one ray from `p` that is asymptotic to `γ`. The space need not be
locally compact. -/
theorem existsUnique_ray (hγ : Isometry γ) (p : X) :
    ∃! α : ℝ≥0 → X, Isometry α ∧ α 0 = p ∧ AtBoundedDist γ α := by
  obtain ⟨α, hα, h0, h⟩ := exists_ray hγ p
  exact ⟨α, ⟨hα, h0, h⟩, fun β ⟨hβ, h0', h'⟩ =>
    ray_eq_of_atBoundedDist hβ hα (h'.symm.trans h) (h0'.trans h0.symm)⟩

end Rays

/-! ### The ideal boundary -/

section Boundary

variable (X : Type*) [MetricSpace X]

/-- Rays are equivalent if they are asymptotic. -/
def raySetoid : Setoid {γ : ℝ≥0 → X // Isometry γ} where
  r γ σ := AtBoundedDist γ.1 σ.1
  iseqv := ⟨fun γ => .refl γ.1, fun h => h.symm, fun h h' => h.trans h'⟩

/-- The **ideal boundary** `X(∞)`: the classes of asymptotic rays (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, p. 335). -/
def IdealBoundary : Type _ := Quotient (raySetoid X)

variable {X}

/-- The class of a ray, its end point in the ideal boundary. -/
def rayEnd {γ : ℝ≥0 → X} (hγ : Isometry γ) : IdealBoundary X := Quotient.mk (raySetoid X) ⟨γ, hγ⟩

theorem rayEnd_eq_iff {γ σ : ℝ≥0 → X} (hγ : Isometry γ) (hσ : Isometry σ) :
    rayEnd hγ = rayEnd hσ ↔ AtBoundedDist γ σ :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

variable [IsCATZeroSpace X] [CompleteSpace X]

/-- Every point of `X` is joined with every point of the ideal boundary by exactly one ray. -/
theorem existsUnique_ray_rayEnd (p : X) (ξ : IdealBoundary X) :
    ∃! α : {γ : ℝ≥0 → X // Isometry γ}, α.1 0 = p ∧ rayEnd α.2 = ξ := by
  induction ξ using Quotient.inductionOn with
  | h γ =>
    obtain ⟨α, ⟨hα, h0, h⟩, hu⟩ := existsUnique_ray γ.2 p
    exact ⟨⟨α, hα⟩, ⟨h0, (rayEnd_eq_iff hα γ.2).2 h.symm⟩, fun β ⟨h0', h'⟩ =>
      Subtype.ext (hu β.1 ⟨β.2, h0', ((rayEnd_eq_iff β.2 γ.2).1 h').symm⟩)⟩

/-- The ray from `p` to the point `ξ` of the ideal boundary. -/
noncomputable def idealRay (p : X) (ξ : IdealBoundary X) : ℝ≥0 → X :=
  (existsUnique_ray_rayEnd p ξ).choose.1

theorem isometry_idealRay (p : X) (ξ : IdealBoundary X) : Isometry (idealRay p ξ) :=
  (existsUnique_ray_rayEnd p ξ).choose.2

@[simp]
theorem idealRay_zero (p : X) (ξ : IdealBoundary X) : idealRay p ξ 0 = p :=
  (existsUnique_ray_rayEnd p ξ).choose_spec.1.1

@[simp]
theorem rayEnd_idealRay (p : X) (ξ : IdealBoundary X) : rayEnd (isometry_idealRay p ξ) = ξ :=
  (existsUnique_ray_rayEnd p ξ).choose_spec.1.2

/-- A ray is the ray from its starting point to its end point in the ideal boundary. -/
theorem idealRay_rayEnd {γ : ℝ≥0 → X} (hγ : Isometry γ) : idealRay (γ 0) (rayEnd hγ) = γ :=
  ray_eq_of_atBoundedDist (isometry_idealRay _ _) hγ
    ((rayEnd_eq_iff _ hγ).1 (rayEnd_idealRay _ _)) (idealRay_zero _ _)

/-- **The rays to a fixed point of the ideal boundary do not diverge**: they depend on the starting
point in a `1`-Lipschitz way, uniformly in the parameter. -/
theorem dist_idealRay_le (p q : X) (ξ : IdealBoundary X) (t : ℝ≥0) :
    dist (idealRay p ξ t) (idealRay q ξ t) ≤ dist p q := by
  have h : AtBoundedDist (idealRay p ξ) (idealRay q ξ) :=
    (rayEnd_eq_iff (isometry_idealRay p ξ) (isometry_idealRay q ξ)).1 (by simp)
  simpa using dist_ray_le (isometry_idealRay p ξ) (isometry_idealRay q ξ) h t

/-- **The ideal boundary seen from a point `p`**: the rays from `p` correspond to the points of the
ideal boundary. -/
noncomputable def rayEquivIdealBoundary (p : X) :
    {γ : ℝ≥0 → X // Isometry γ ∧ γ 0 = p} ≃ IdealBoundary X where
  toFun γ := rayEnd γ.2.1
  invFun ξ := ⟨idealRay p ξ, isometry_idealRay p ξ, idealRay_zero p ξ⟩
  left_inv := by
    rintro ⟨γ, hγ, rfl⟩
    exact Subtype.ext (idealRay_rayEnd hγ)
  right_inv ξ := rayEnd_idealRay p ξ

end Boundary

end TopComb.HadamardSpaces
