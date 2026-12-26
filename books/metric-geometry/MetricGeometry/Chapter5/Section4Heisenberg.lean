module

public import TopComb.HeisenbergGroup.Overview
import TopComb.CarnotCaratheodory.Curves

/-!
# Chapter 5, Section 4: the Heisenberg group

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.4.3, pp. 188 and 191–193:
Exercises 5.4.17–5.4.20 and the statements of the text on the Heisenberg group.

The space `ℝ³` with the product `(x, y, z) (x₁, y₁, z₁) = (x + x₁, y + y₁, z + z₁ + x y₁)` and the
Carnot–Carathéodory distance `d_H` of the fields `V = (1, 0, 0)` and `W = (0, 1, x)` is
`TopComb.HeisenbergGroup.Heis`. The coordinates of a point are `coords p = (x, y, z)`. In addition
`planar p = x + i y` and `height p = z - x y / 2` are used. The left invariant Riemannian distance
`d` is `riemannianDist`.
-/

@[expose] public section

open Set MeasureTheory TauCeti Complex TopComb.HeisenbergGroup TopComb.HeisenbergGroup.Heis
open TopComb.CarnotCaratheodory TopComb.LengthStructures TopComb.MetricCurves
open TopComb.PointedConvergence
open Filter
open scoped Real ENNReal Topology Manifold

namespace MetricGeometry

/-! ### The distance -/

/-- **The distance `d_H`** (5.20) (p. 188): `d_H(p, q) < r` if and only if there is a path
`(x, y, z)` from `p` to `q` with `z' = x y'` at almost all times and with
`∫ √(x'² + y'²) dt < r`. -/
theorem heisenberg_dist_lt_iff {p q : Heis} {r : ℝ} (hr : 0 < r) :
    dist p q < r ↔ ∃ (γ : ℝ → ℝ × ℝ × ℝ) (a b : ℝ), IsPiecewiseC1 γ a b ∧ γ a = coords p ∧
      γ b = coords q ∧
      (∀ᵐ t, t ∈ Ioc a b → (deriv γ t).2.2 = (γ t).1 * (deriv γ t).2.1) ∧
      ∫⁻ t in Ioc a b, ENNReal.ofReal √((deriv γ t).1 ^ 2 + (deriv γ t).2.1 ^ 2) <
        ENNReal.ofReal r := by
  have hn (v : ℝ × ℝ × ℝ) : ‖(⟨v.1, v.2.1⟩ : ℂ)‖ₑ = ENNReal.ofReal √(v.1 ^ 2 + v.2.1 ^ 2) := by
    rw [← ofReal_norm, Complex.norm_def, Complex.normSq_apply, sq, sq]
  rw [← ENNReal.ofReal_lt_ofReal_iff hr, ← edist_dist, edist_lt_iff]
  refine exists_congr fun γ => exists_congr fun a => exists_congr fun b => ?_
  refine and_congr_right fun hγ => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_,
    fun ⟨h1, h2⟩ => ?_⟩
  · have h1 : ∀ᵐ t ∂volume.restrict (Ioc a b), (deriv γ t).2.2 = (γ t).1 * (deriv γ t).2.1 := by
      have hm : AEMeasurable (fun t => controlNorm leftFields (γ t) (deriv γ t))
          (volume.restrict (Ioc a b)) :=
        aemeasurable_controlNorm (U := univ)
          (fun i => (contDiff_leftFields (n := 0) i).continuous.continuousOn) measurableSet_Ioc
          (hγ.continuousOn.mono Ioc_subset_Icc_self) (mapsTo_univ _ _) (measurable_deriv γ)
      filter_upwards [ae_lt_top' hm (h.trans_le le_top).ne] with t ht
      by_contra h5
      exact ht.ne (controlNorm_leftFields_of_ne h5)
    refine ⟨(ae_restrict_iff' measurableSet_Ioc).1 h1, (lintegral_congr_ae ?_).trans_lt h⟩
    filter_upwards [h1] with t ht
    rw [controlNorm_leftFields_of_eq ht, hn]
  · refine (lintegral_congr_ae ?_).trans_lt h2
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).2 h1] with t ht
    rw [controlNorm_leftFields_of_eq ht, hn]

/-- **The conditions of the theorem of Chow and Rashevsky** (p. 188) hold: the bracket of `V` and
`W` is `(0, 0, 1)`, the distance is finite, and it induces the topology of `ℝ³`. -/
theorem heisenberg_topology :
    (∀ p, VectorField.lieBracket ℝ (leftFields 0) (leftFields 1) p = (0, 0, 1)) ∧
      IsBracketGenerating leftFields univ ∧
      (∀ p q, controlDistance leftFields univ p q ≠ ∞) ∧ IsHomeomorph coords :=
  ⟨lieBracket_leftFields, isBracketGenerating_leftFields, controlDistance_leftFields_ne_top,
    coordsHomeomorph.isHomeomorph⟩

/-- **The Heisenberg group** (p. 192): the product in the coordinates. -/
theorem heisenberg_mul (x y z x₁ y₁ z₁ : ℝ) :
    coords.symm (x, y, z) * coords.symm (x₁, y₁, z₁) =
      coords.symm (x + x₁, y + y₁, z + z₁ + x * y₁) := by
  apply coords.injective
  rw [coords_mul]
  simp

/-- **Left translations** (p. 192): the differential of the left translation by `(x₀, y₀, z₀)` is
`(x, y, z) ↦ (x, y, z + x₀ y)`, and it sends the fields `V` and `W` at `p` to the fields at the
image of `p`. -/
theorem heisenberg_leftInvariant (g : Heis) :
    ∃ A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ, (∀ u, A u = (u.1, u.2.1, u.2.2 + (coords g).1 * u.2.1)) ∧
      ∀ p : ℝ × ℝ × ℝ, HasFDerivAt (fun q => coords (g * coords.symm q)) A p ∧
        ∀ i, A (leftFields i p) = leftFields i (coords (g * coords.symm p)) := by
  refine ⟨linearPart 1 one_ne_zero (coords g).1, fun u => by simp, fun p => ⟨?_, fun i => ?_⟩⟩
  · have h : (fun q => coords (g * coords.symm q)) =
        fun q => linearPart 1 one_ne_zero (coords g).1 q + coords g := by
      funext q
      rw [coords_mul, Equiv.apply_symm_apply]
      ext <;> simp <;> ring
    rw [h]
    exact (linearPart 1 one_ne_zero (coords g).1).hasFDerivAt.add_const _
  · fin_cases i <;> simp [leftFields, coords_mul, add_comm]

/-- **The distance `d_H` is left invariant** (p. 192). -/
theorem heisenberg_dist_mul_left (g p q : Heis) : dist (g * p) (g * q) = dist p q :=
  Heis.dist_mul_left g p q

/-! ### Shortest paths -/

/-- **Points on a vertical line** (p. 191): for `z ≠ 0` and each direction `u` there is a shortest
path from `(0, 0, 0)` to `(0, 0, z)`. Its projection starts in the direction `u` and is a circle
through the origin, of radius `√(|z| / π)`. The distance is `2 √(π |z|)`. -/
theorem shortest_paths_vertical {z : ℝ} (hz : z ≠ 0) :
    dist 1 (coords.symm (0, 0, z)) = 2 * √(π * |z|) ∧
      ∃ k : ℝ, |k|⁻¹ = √(|z| / π) ∧ ∀ u : ℂ, ‖u‖ = 1 →
        IsShortestPath (geodesic u k) 0 (2 * √(π * |z|)) ∧ geodesic u k 0 = 1 ∧
        geodesic u k (2 * √(π * |z|)) = coords.symm (0, 0, z) ∧
        HasDerivAt (fun t => planar (geodesic u k t)) u 0 ∧
        ∀ t, ‖planar (geodesic u k t) - I * u / k‖ = √(|z| / π) := by
  have h0 : coords.symm (0, 0, z) = Heis.mk 0 z := by
    apply coords.injective
    rw [Equiv.apply_symm_apply, coords_mk]
    simp
  have h1 : dist 1 (Heis.mk 0 z) = 2 * √(π * |z|) := by
    rw [dist_one_eq_of_planar_eq_zero (planar_mk _ _), height_mk]
  obtain ⟨k, hk, hk1, H⟩ := exists_geodesic_vertical hz
  have hk2 : |k|⁻¹ = √(|z| / π) := by rw [hk1, ← Real.sqrt_inv, inv_div]
  rw [h0, h1]
  rw [h1] at H
  refine ⟨rfl, k, hk2, fun u hu => ⟨?_, geodesic_apply_zero u k, (H u hu).2, ?_, fun t => ?_⟩⟩
  · simpa using isShortestPath_geodesic hu (by positivity) (H u hu).1 1
  · simpa using hasDerivAt_planarGeodesic u k 0
  · rw [planar_geodesic, planarGeodesic_of_ne hk, arc,
      show I * u / k * (1 - exp ((k * t : ℝ) * I)) - I * u / k =
        -(I * u / k * exp ((k * t : ℝ) * I)) by ring, norm_neg, norm_mul, norm_exp_ofReal_mul_I]
    simp [hu, ← hk2]

/-- **Exercise 5.4.17** (p. 191): a path parametrized by arc length is a shortest path if and only
if it is a left translate of a path `geodesic u k` with `|k| L ≤ 2 π`. By
`exercise_5_4_17_projection` these are the lifts of segments and of circular arcs of radius
`1 / |k|`, that is, of length at most one full circle. -/
theorem exercise_5_4_17 {γ : ℝ → Heis} {L : ℝ} (hL : 0 ≤ L) (hγ : HasUnitSpeedOn γ (Icc 0 L)) :
    IsShortestPath γ 0 L ↔ ∃ (u : ℂ) (k : ℝ), ‖u‖ = 1 ∧ |k| * L ≤ 2 * π ∧
      ∀ t ∈ Icc 0 L, γ t = γ 0 * geodesic u k t :=
  isShortestPath_iff hL hγ

/-- **Exercise 5.4.17** (p. 191), the projections to the plane: the projection of the path
`p * geodesic u k` is a segment for `k = 0`, and for `k ≠ 0` it is an arc of a circle of radius
`1 / |k|`. -/
theorem exercise_5_4_17_projection (p : Heis) {u : ℂ} (hu : ‖u‖ = 1) (k t : ℝ) :
    (k = 0 → planar (p * geodesic u k t) = planar p + t * u) ∧
      (k ≠ 0 → ‖planar (p * geodesic u k t) - (planar p + I * u / k)‖ = 1 / |k|) := by
  refine ⟨?_, fun hk => ?_⟩
  · rintro rfl
    rw [planar_mul, planar_geodesic, planarGeodesic_zero]
  · rw [planar_mul, planar_geodesic, planarGeodesic_of_ne hk, arc,
      show planar p + I * u / k * (1 - exp ((k * t : ℝ) * I)) - (planar p + I * u / k) =
        -(I * u / k * exp ((k * t : ℝ) * I)) by ring, norm_neg, norm_mul, norm_exp_ofReal_mul_I]
    simp [hu]

/-- **Exercise 5.4.17** (p. 191), **shortest paths split**: the shortest paths `p * geodesic u k`
for the real numbers `k` start at the same point `p` in the same direction `u`, and any two of them
differ on every interval `[0, ε]`. -/
theorem exercise_5_4_17_splitting (p : Heis) {u : ℂ} (hu : ‖u‖ = 1) :
    (∀ k : ℝ, p * geodesic u k 0 = p ∧
      HasDerivAt (fun t => planar (p * geodesic u k t)) u 0 ∧
      ∀ L, 0 ≤ L → |k| * L ≤ 2 * π → IsShortestPath (fun t => p * geodesic u k t) 0 L) ∧
    ∀ k l : ℝ, k ≠ l → ∀ ε > 0,
      ¬EqOn (fun t => p * geodesic u k t) (fun t => p * geodesic u l t) (Icc 0 ε) := by
  refine ⟨fun k => ⟨by simp, ?_, fun L hL hk => isShortestPath_geodesic hu hL hk p⟩,
    fun k l hkl ε hε h => not_eqOn_geodesic (norm_pos_iff.1 (hu ▸ one_pos)) hkl hε
      fun t ht => mul_left_cancel (h ht)⟩
  have h := (hasDerivAt_planarGeodesic u k 0).const_add (planar p)
  simpa using h

/-- **Uniqueness of shortest paths**: two points with different projections to the plane are joined
by only one shortest path. -/
theorem shortest_path_unique {γ δ : ℝ → Heis} {L : ℝ} (hL : 0 ≤ L)
    (hγ : HasUnitSpeedOn γ (Icc 0 L)) (hδ : HasUnitSpeedOn δ (Icc 0 L))
    (h1 : IsShortestPath γ 0 L) (h2 : IsShortestPath δ 0 L) (h3 : γ 0 = δ 0) (h4 : γ L = δ L)
    (h : planar (γ 0) ≠ planar (γ L)) : EqOn γ δ (Icc 0 L) :=
  eqOn_of_planar_ne hL hγ hδ h1 h2 h3 h4 h

/-! ### The formula for the distance -/

/-- **Exercise 5.4.18** (p. 191), the formula for the distance of `(x, y, z)` and `(x₁, y₁, z₁)`.
Let `w = √((x₁ - x)² + (y₁ - y)²)` and `h = z₁ - z - (x + x₁) (y₁ - y) / 2`. The distance is `w` if
`h = 0`, and `2 √(π |h|)` if `w = 0`. Otherwise it is `w φ / sin φ` for the only `φ` between `0` and
`π` with `4 |h| sin² φ = w² (φ - sin φ cos φ)`. -/
theorem exercise_5_4_18 (x y z x₁ y₁ z₁ : ℝ) {w h : ℝ}
    (hw : w = √((x₁ - x) ^ 2 + (y₁ - y) ^ 2)) (hh : h = z₁ - z - (x + x₁) * (y₁ - y) / 2) :
    (h = 0 → dist (coords.symm (x, y, z)) (coords.symm (x₁, y₁, z₁)) = w) ∧
    (w = 0 → dist (coords.symm (x, y, z)) (coords.symm (x₁, y₁, z₁)) = 2 * √(π * |h|)) ∧
    (w ≠ 0 → h ≠ 0 → ∃ φ ∈ Ioo 0 π,
      4 * |h| * Real.sin φ ^ 2 = w ^ 2 * (φ - Real.sin φ * Real.cos φ) ∧
      (∀ ψ ∈ Ioo 0 π, 4 * |h| * Real.sin ψ ^ 2 = w ^ 2 * (ψ - Real.sin ψ * Real.cos ψ) → ψ = φ) ∧
      dist (coords.symm (x, y, z)) (coords.symm (x₁, y₁, z₁)) = w * (φ / Real.sin φ)) := by
  set p := (coords.symm (x, y, z))⁻¹ * coords.symm (x₁, y₁, z₁) with hp
  have h1 : ‖planar p‖ = w := by
    rw [hp, planar_inv_mul, hw, Complex.norm_def, Complex.normSq_apply]
    simp [planar, sq]
  have h2 : height p = h := by
    rw [hp, height_inv_mul, hh]
    simp [planar, height]
    ring
  rw [dist_eq_dist_one, ← hp, ← h1, ← h2]
  refine ⟨dist_one_of_height_eq_zero,
    fun h3 => dist_one_eq_of_planar_eq_zero (norm_eq_zero.1 h3), fun h3 h4 => ?_⟩
  obtain ⟨φ, ⟨h5, h6⟩, h7⟩ := existsUnique_halfAngle (norm_ne_zero_iff.1 h3) h4
  exact ⟨φ, h5, h6, fun ψ h8 h9 => h7 ψ ⟨h8, h9⟩, dist_one_eq_mul_div_sin h5 h6⟩

/-- **Exercise 5.4.18** (p. 191), the conclusion of the theorem on balls and boxes: the closed ball
of radius `ε` about `(0, 0, 0)` contains the points with `|x|, |y| ≤ ε / 6`, `|z| ≤ (ε / 6)²`, and
all its points satisfy `|x|, |y| ≤ ε`, `|z| ≤ ε²`. The left translations give the same for the balls
about other points. -/
theorem exercise_5_4_18_ball_box {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ x y z : ℝ, |x| ≤ ε / 6 → |y| ≤ ε / 6 → |z| ≤ (ε / 6) ^ 2 →
      dist 1 (coords.symm (x, y, z)) ≤ ε) ∧
    ∀ x y z : ℝ, dist 1 (coords.symm (x, y, z)) ≤ ε → |x| ≤ ε ∧ |y| ≤ ε ∧ |z| ≤ ε ^ 2 := by
  refine ⟨fun x y z h1 h2 h3 => ?_, fun x y z h => ?_⟩
  · rw [dist_comm]
    exact box_subset_closedBall_one hε (by simpa [box] using ⟨h1, h2, h3⟩)
  · rw [dist_comm] at h
    simpa [box] using closedBall_one_subset_box ε h

/-- **The Hausdorff dimension** of the Heisenberg group with the distance `d_H` is `4`, and the
balls have positive finite measure of dimension `4`. -/
theorem heisenberg_dimH : dimH (univ : Set Heis) = 4 ∧
    ∀ (p : Heis) (r : ℝ), 0 < r → μH[4] (Metric.closedBall p r) ≠ 0 ∧
      μH[4] (Metric.closedBall p r) ≠ ∞ :=
  ⟨dimH_univ, fun p r hr =>
    ⟨hausdorffMeasure_closedBall_ne_zero p hr, hausdorffMeasure_closedBall_ne_top p r⟩⟩

/-! ### The Riemannian distance -/

/-- **Exercise 5.4.19** (p. 192): the quotient of the left invariant Riemannian distance `d` and the
distance `d_H` tends to `1` as `d(p, q) → ∞`. -/
theorem exercise_5_4_19 :
    Tendsto (fun x : Heis × Heis => riemannianDist x.1 x.2 / dist x.1 x.2)
      (comap (fun x : Heis × Heis => riemannianDist x.1 x.2) atTop) (𝓝 1) := by
  rw [comap_riemannianDist_atTop]
  exact tendsto_riemannianDist_div_dist

/-- **The remark after Exercise 5.4.19** (p. 192): the difference of the two distances is
bounded. -/
theorem exercise_5_4_19_bounded : ∃ C, ∀ p q : Heis, |riemannianDist p q - dist p q| ≤ C :=
  ⟨4 * π, abs_riemannianDist_sub_dist_le⟩

/-! ### Dilations and cones -/

/-- **Exercise 5.4.20** (p. 193): the differential of `A_t(x, y, z) = (t x, t y, t² z)` sends the
vectors `a V + b W` at `p` to the vectors `t a V + t b W` at `A_t p`, so `A_t` leaves the
distribution invariant and multiplies the length of a velocity vector by `|t|`. -/
theorem exercise_5_4_20 (t : ℝ) (p : ℝ × ℝ × ℝ) :
    ∃ A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ, (∀ u, A u = (t * u.1, t * u.2.1, t ^ 2 * u.2.2)) ∧
      HasFDerivAt (fun q : ℝ × ℝ × ℝ => (t * q.1, t * q.2.1, t ^ 2 * q.2.2)) A p ∧
      ∀ a b : ℝ, A (a • leftFields 0 p + b • leftFields 1 p) =
        (t * a) • leftFields 0 (A p) + (t * b) • leftFields 1 (A p) := by
  let A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (t • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((t • ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((t ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have hA (u : ℝ × ℝ × ℝ) : A u = (t * u.1, t * u.2.1, t ^ 2 * u.2.2) := rfl
  refine ⟨A, hA, A.hasFDerivAt, fun a b => ?_⟩
  rw [hA, hA]
  ext <;> simp [leftFields]
  ring

/-- **Exercise 5.4.20** (p. 193), the length (5.20) of admissible paths: the map `A_t` multiplies it
by `|t|`. -/
theorem exercise_5_4_20_length {t : ℝ} (ht : t ≠ 0) {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (h : ∀ᵐ s, s ∈ Ioc a b → (deriv γ s).2.2 = (γ s).1 * (deriv γ s).2.1) :
    ∀ δ : ℝ → ℝ × ℝ × ℝ, (δ = fun s => (t * (γ s).1, t * (γ s).2.1, t ^ 2 * (γ s).2.2)) →
      (∀ᵐ s, s ∈ Ioc a b → (deriv δ s).2.2 = (δ s).1 * (deriv δ s).2.1) ∧
      ∫ s in a..b, √((deriv δ s).1 ^ 2 + (deriv δ s).2.1 ^ 2) =
        |t| * ∫ s in a..b, √((deriv γ s).1 ^ 2 + (deriv γ s).2.1 ^ 2) := by
  rintro δ rfl
  have h1 (s : ℝ) : deriv (fun s => (t * (γ s).1, t * (γ s).2.1, t ^ 2 * (γ s).2.2)) s =
      (t * (deriv γ s).1, t * (deriv γ s).2.1, t ^ 2 * (deriv γ s).2.2) := by
    have h2 := (linearPart t ht 0).comp_fderiv (f := γ) (x := s)
    have h3 := DFunLike.congr_fun h2 1
    simpa [Function.comp_def, fderiv_apply_one_eq_deriv] using h3
  refine ⟨?_, ?_⟩
  · filter_upwards [h] with s hs hs'
    rw [h1]
    simp only [hs hs']
    ring
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [h1]
    rw [show (t * (deriv γ s).1) ^ 2 + (t * (deriv γ s).2.1) ^ 2 =
      t ^ 2 * ((deriv γ s).1 ^ 2 + (deriv γ s).2.1 ^ 2) by ring, Real.sqrt_mul (sq_nonneg t),
      Real.sqrt_sq_eq_abs]

/-- **The dilations** (p. 192): `d_H(A_t p, A_t q) = |t| d_H(p, q)`. -/
theorem heisenberg_dist_dilation (t : ℝ) (p q : Heis) :
    coords (dilation t p) = (t * (coords p).1, t * (coords p).2.1, t ^ 2 * (coords p).2.2) ∧
      dist (dilation t p) (dilation t q) = |t| * dist p q :=
  ⟨coords_dilation t p, dist_dilation t p q⟩

/-- **The tangent cone** and **the asymptotic cone** of the Heisenberg group with the distance `d_H`
(p. 193) are the group itself. -/
theorem heisenberg_cones (p : Heis) :
    IsTangentCone p (1 : Heis) ∧ IsAsymptoticCone p (1 : Heis) :=
  ⟨isTangentCone_heis p, isAsymptoticCone_heis p⟩

/-- **The asymptotic cone of the Heisenberg group with the left invariant Riemannian distance**
(p. 193) is the group with the distance `d_H`. -/
theorem heisenberg_asymptoticCone_riemannian (p : Nil) :
    letI : MetricSpace Nil := MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) Nil
    IsAsymptoticCone p (1 : Heis) :=
  isAsymptoticCone_nil p

end MetricGeometry
