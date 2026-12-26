module

public import TopComb.AlexandrovDirections.Bishop
public import TopComb.Globalization.Diameter
public import TopComb.MetricCones.SpaceForms

/-!
# Chapter 10, Section 6: the inequality of Bishop

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 374 f.: 10.6.8–10.6.11.

Alexandrov spaces are the spaces with `IsAlexandrov k X`. The dimension is the Hausdorff dimension,
`μ_n` is the Hausdorff measure `μHE[n]`, and `modelVolume k n r` is the volume of a ball of radius
`r` in the `n`-dimensional space of constant curvature `k`, see `MetricGeometry.space_form_volume`.

The space of constant curvature `k` and dimension `n` is `KCone k (AngSphere (EuclideanSpace ℝ (Fin
n)))`, the `k`-cone over the unit sphere of `ℝⁿ` with the angular metric. It is isometric to `ℝⁿ`,
to a sphere or to a hyperbolic space with a scaled metric, see `proposition_10_6_10_space_forms`. The
`k`-cone over the space of directions at `p` is `KCone k (SpaceOfDirections p)`, and its origin is
`apex`.
-/

@[expose] public section

open Real Set Metric MeasureTheory Measure TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces
open TopComb.AlexandrovVolume TopComb.Globalization TopComb.Discontinuity TopComb.MetricConvergence
open TopComb.MetricCones TopComb.MetricCones.KCone TopComb.MetricAngles TopComb.TangentCones
open TopComb.AlexandrovDirections
open TopComb (HyperbolicSpace)
open scoped ENNReal

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] {k : ℝ} {n : ℕ}

/-! ### Volumes of balls -/

section Volume

variable [MeasurableSpace X] [BorelSpace X]

variable (k) in
/-- **Theorem 10.6.8** (Bishop's inequality, p. 374): let `X` be an `n`-dimensional Alexandrov space
of curvature at least `k`. For every `p` and `r > 0` the volume of the ball of radius `r` about `p`
is at most the volume of a ball of radius `r` in the `n`-dimensional space of curvature `k`. -/
theorem theorem_10_6_8 [H : IsAlexandrov k X] (hn : dimH (univ : Set X) = n) (p : X) (r : ℝ) :
    μHE[n] (ball p r) ≤ modelVolume k n r :=
  H.measure_ball_le_modelVolume k hn.le p r

variable (k) in
/-- **Theorem 10.6.8** (p. 374) for complete locally compact length spaces of curvature at least `k`
near every point, with the convention on p. 351 that `X` is none of the exceptional one-dimensional
spaces. -/
theorem theorem_10_6_8_local [CompleteSpace X] [LocallyCompactSpace X] [IsLengthSpace X]
    [CurvatureGE k X] (hX : ¬ IsExceptional k X) (hn : dimH (univ : Set X) = n) (p : X) (r : ℝ) :
    μHE[n] (ball p r) ≤ modelVolume k n r :=
  (isAlexandrov_of_curvatureGE_of_locallyCompact hX).measure_ball_le_modelVolume k hn.le p r

/-- **Corollary 10.6.9** (p. 374): an `n`-dimensional Alexandrov space of curvature at least `k > 0`
has at most the volume of the unit sphere of `ℝⁿ⁺¹` divided by `k ^ (n / 2)`. -/
theorem corollary_10_6_9 [H : IsAlexandrov k X] (hk : 0 < k) (hn1 : 1 ≤ n)
    (hn : dimH (univ : Set X) = n) : μHE[n] (univ : Set X) ≤
      μHE[n] (univ : Set (AngSphere (EuclideanSpace ℝ (Fin (n + 1))))) /
        ENNReal.ofReal (k ^ ((n : ℝ) / 2)) := by
  rw [show k ^ ((n : ℝ) / 2) = √k ^ n by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hk.le]; ring_nf]
  exact H.measure_univ_le_sphere hk (Nat.one_le_iff_ne_zero.1 hn1) hn.le

end Volume

/-! ### Noncontracting maps -/

variable (k) in
/-- **Proposition 10.6.10** (p. 374): for a point `p` of an `n`-dimensional Alexandrov space `X` of
curvature at least `k` there is a noncontracting map `f` from `X` to the `n`-dimensional space of
curvature `k` with `dist (f p) (f x) = dist p x` for all `x`. -/
theorem proposition_10_6_10 [H : IsAlexandrov k X] (hn : dimH (univ : Set X) = n) (p : X) :
    ∃ f : X → KCone k (AngSphere (EuclideanSpace ℝ (Fin n))),
      (∀ x y, dist x y ≤ dist (f x) (f y)) ∧ ∀ x, dist (f p) (f x) = dist p x :=
  let ⟨f, _, h1, h2⟩ := H.exists_dist_le_model hn p
  ⟨f, h2, h1⟩

/-- **Proposition 10.6.10** (p. 374) for the three kinds of spaces of constant curvature: the
Euclidean space for `k = 0`, the unit sphere of `ℝ × ℝⁿ` with the angular metric multiplied by `1 / √k` for
`k > 0`, and the hyperbolic space with the metric multiplied by `1 / √(-k)` for `k < 0`. -/
theorem proposition_10_6_10_space_forms [H : IsAlexandrov k X] (hn : dimH (univ : Set X) = n)
    (p : X) :
    (k = 0 → ∃ f : X → EuclideanSpace ℝ (Fin n),
      (∀ x y, dist x y ≤ dist (f x) (f y)) ∧ ∀ x, dist (f p) (f x) = dist p x) ∧
    (0 < k → ∃ f : X → ScaledSpace (1 / √k) (AngSphere (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))),
      (∀ x y, dist x y ≤ dist (f x) (f y)) ∧ ∀ x, dist (f p) (f x) = dist p x) ∧
    (k < 0 → ∃ f : X → ScaledSpace (1 / √(-k)) (HyperbolicSpace (EuclideanSpace ℝ (Fin n))),
      (∀ x y, dist x y ≤ dist (f x) (f y)) ∧ ∀ x, dist (f p) (f x) = dist p x) := by
  obtain ⟨f, h1, h2⟩ := proposition_10_6_10 k hn p
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · subst hk
    let e := euclideanEquiv (EuclideanSpace ℝ (Fin n))
    exact ⟨e ∘ f, fun x y => (h1 x y).trans (e.dist_eq _ _).ge,
      fun x => (e.dist_eq _ _).trans (h2 x)⟩
  · let e := scaledSphereEquiv (EuclideanSpace ℝ (Fin n)) hk
    exact ⟨e ∘ f, fun x y => (h1 x y).trans (e.dist_eq _ _).ge,
      fun x => (e.dist_eq _ _).trans (h2 x)⟩
  · let e := scaledHyperbolicEquiv (EuclideanSpace ℝ (Fin n)) hk
    exact ⟨e ∘ f, fun x y => (h1 x y).trans (e.dist_eq _ _).ge,
      fun x => (e.dist_eq _ _).trans (h2 x)⟩

/-- **Lemma 10.6.11** (p. 375): let `X` be an Alexandrov space of curvature at least `k` and `p` a
point. Let `log` be a map to the `k`-cone over the space of directions at `p` that sends `p` to the
origin and every `x ≠ p` to the point at the distance `dist p x` from the origin on the direction of
a shortest path from `p` to `x`. Then `log` is noncontracting. The dimension of `X` can be
infinite. -/
theorem lemma_10_6_11 [IsAlexandrov k X] {p : X} {log : X → KCone k (SpaceOfDirections p)}
    (h0 : log p = apex) (h : ∀ x, x ≠ p → ∃ γ : ShortestFrom p,
      IsShortestTo γ x ∧ log x = mk k (dist p x) (direction γ)) (x y : X) :
    dist x y ≤ dist (log x) (log y) :=
  IsLogMap.dist_le ⟨h0, h⟩ x y

variable (k) in
/-- **The map of Lemma 10.6.11 exists** (p. 375), and it preserves the distances from `p`. -/
theorem lemma_10_6_11_exists [H : IsAlexandrov k X] (p : X) :
    ∃ log : X → KCone k (SpaceOfDirections p), log p = apex ∧
      (∀ x, x ≠ p → ∃ γ : ShortestFrom p,
        IsShortestTo γ x ∧ log x = mk k (dist p x) (direction γ)) ∧
      ∀ x, dist (log p) (log x) = dist p x := by
  have := H.isGeodesicSpace
  obtain ⟨L, hL⟩ := exists_isLogMap k p
  exact ⟨L, hL.map_base, hL.exists_eq_mk, fun x => by
    rw [hL.map_base, dist_apex_left, hL.radius_eq]⟩

end MetricGeometry
