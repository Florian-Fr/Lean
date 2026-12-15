module

public import TopComb.MetricThickening.Circle.Defs
public import TopComb.Rips.ConvexZero
public import TopComb.Rips.OrthogonalCircles
public import TopComb.Rips.Critical.CircleUpper
public import TopComb.Rips.Critical.SimplexThreshold
public import TopComb.Rips.Critical.SimplexLower
public import TopComb.Rips.Critical.RegularSimplexCritical
public import TopComb.Circle.TrigMoment

@[expose] public section

/-!
# Borsuk–Ulam theorems with zeros in convex hulls of small sets (Section 3)

Theorems 1, 2 and 3 of arXiv:1907.06276: an odd continuous map `S¹ → ℝ^{2k+1}`,
`S^{2n−1} → ℝ^{2kn+2n−1}` or `Sⁿ → ℝⁿ⁺²` has the origin in the convex hull of the image of a set of
diameter at most `2πk/(2k+1)`, `2πk/(2k+1)` or `r_n` (`exists_small_zero_hull_circle`,
`exists_small_zero_hull_odd_sphere`, `exists_zero_hull_at_simplex_angle`); the reformulation of
Theorem 1 for arbitrary continuous maps (`exists_small_antipodal_balance_circle`); the remark on
maps from `S^{2n}` (`exists_small_zero_hull_even_sphere`); and the sharpness of Theorems 1 and 3
(`exists_odd_map_avoiding_zero_below_circle_scale`, `symMomentGeo_avoids_zero_below_critical_scale`,
`inclusion_avoids_zero_below_simplex_angle`, `exists_odd_map_avoiding_zero_below_simplex_angle`).

Spheres are geodesic spheres `TopComb.Rips.GeoSphere n` (the unit sphere of `ℝⁿ⁺¹` with the angle
metric, so great circles have length `2π`), diameters are `Metric.diam`, and the sets `X` are
finite. The proofs use the coindex of Vietoris–Rips complexes in place of their homotopy types:
for every scale `r` above the bound the antipodal action on `VR(Sⁿ; r)` has the required coindex
(`TopComb.Rips.cnk_circle_odd_le` of arXiv:2301.00246 for Theorem 1,
`TopComb.Rips.cnk_sphere_odd_le` from orthogonal circle samples for Theorem 2,
`TopComb.Rips.cnk_succ_succ_eq_simplexAngle` for Theorem 3), Borsuk–Ulam gives a zero of the
affine extension of `f`, and compactness passes to the bound itself
(`TopComb.Rips.exists_finset_diam_le_of_cnk_le`).
-/

noncomputable section

open Real Set
open TopComb TopComb.Rips TopComb.Circle

namespace TopComb.CircleThickening

theorem two_pi_mul_div_lt_pi (k : ℕ) : 2 * π * k / (2 * k + 1) < π := by
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [pi_pos]

theorem two_pi_mul_div_nonneg (k : ℕ) : 0 ≤ 2 * π * k / (2 * k + 1) := by positivity

/-- Points of a set of the geodesic sphere are at distance at most its diameter. -/
theorem dist_le_diam_geoSphere {n : ℕ} {X : Set (GeoSphere n)} {x y : GeoSphere n} (hx : x ∈ X)
    (hy : y ∈ X) : dist x y ≤ Metric.diam X :=
  Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ X)) hx hy

/-- **Theorem 1** of arXiv:1907.06276. If `f : S¹ → ℝ^{2k+1}` is odd and continuous, then there is
a subset `X ⊆ S¹` of diameter at most `2πk/(2k+1)` such that `conv(f(X))` contains the origin. -/
theorem exists_small_zero_hull_circle (k : ℕ)
    (f : C(GeoSphere 1, EuclideanSpace ℝ (Fin (2 * k + 1))))
    (hf : ∀ x, f (-x) = -f x) :
    ∃ X : Set (GeoSphere 1), X.Finite ∧ Metric.diam X ≤ 2 * π * k / (2 * k + 1) ∧
      (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) ∈ convexHull ℝ (f '' X) := by
  have hb : cnk 1 (2 * k + 1) ≤ 2 * π * k / (2 * k + 1) := by
    simpa using cnk_circle_odd_le k
  obtain ⟨A, hA, h0⟩ := exists_finset_diam_le_of_cnk_le (two_pi_mul_div_lt_pi k) hb f hf
  exact ⟨A, A.finite_toSet, hA, h0⟩

/-- **The reformulation after Theorem 1 of arXiv:1907.06276.** If `f : S¹ → ℝ^{2k+1}` is continuous,
then there is a subset `{x₁, …, x_m} ⊆ S¹` of diameter at most `2πk/(2k+1)` with
`∑ λᵢ f(xᵢ) = ∑ λᵢ f(−xᵢ)` for some convex coefficients `λᵢ`. -/
theorem exists_small_antipodal_balance_circle (k : ℕ)
    (f : C(GeoSphere 1, EuclideanSpace ℝ (Fin (2 * k + 1)))) :
    ∃ (m : ℕ) (x : Fin m → GeoSphere 1) (w : Fin m → ℝ),
      Metric.diam (range x) ≤ 2 * π * k / (2 * k + 1) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∑ i, w i • f (x i) = ∑ i, w i • f (-x i) := by
  let g : C(GeoSphere 1, EuclideanSpace ℝ (Fin (2 * k + 1))) :=
    ⟨fun x => f x - f (-x), f.continuous.sub (f.continuous.comp GeoSphere.isometry_neg.continuous)⟩
  obtain ⟨X, hXf, hXd, h0⟩ := exists_small_zero_hull_circle k g fun x => by simp [g]
  obtain ⟨x, w, hw, hzero, hx⟩ := exists_weights_of_zero_mem_convexHull h0
  refine ⟨_, x, w, ?_, hw.1, hw.2, ?_⟩
  · refine (Metric.diam_mono ?_ hXf.isBounded).trans hXd
    rintro _ ⟨i, rfl⟩
    exact hx i
  · rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa [g, smul_sub] using hzero

/-- **Theorem 2** of arXiv:1907.06276. If `f : S^{2n−1} → ℝ^{2kn+2n−1}` is odd and continuous, then
there is a subset `X ⊆ S^{2n−1}` of diameter at most `2πk/(2k+1)` such that `conv(f(X))`
contains the origin. -/
theorem exists_small_zero_hull_odd_sphere (n k : ℕ) (hn : 1 ≤ n)
    (f : C(GeoSphere (2 * n - 1), EuclideanSpace ℝ (Fin (2 * k * n + 2 * n - 1))))
    (hf : ∀ x, f (-x) = -f x) :
    ∃ X : Set (GeoSphere (2 * n - 1)), X.Finite ∧ Metric.diam X ≤ 2 * π * k / (2 * k + 1) ∧
      (0 : EuclideanSpace ℝ (Fin (2 * k * n + 2 * n - 1))) ∈ convexHull ℝ (f '' X) := by
  obtain ⟨A, hA, h0⟩ :=
    exists_finset_diam_le_of_cnk_le (two_pi_mul_div_lt_pi k) (cnk_sphere_odd_le k hn) f hf
  exact ⟨A, A.finite_toSet, hA, h0⟩

/-- For `d ≤ e` the geodesic sphere `Sᵈ` embeds isometrically and oddly into `Sᵉ`, as the
intersection with a linear subspace. -/
theorem exists_odd_isometry_geoSphere {d e : ℕ} (h : d ≤ e) :
    ∃ ι : GeoSphere d → GeoSphere e, Isometry ι ∧ ∀ x, ι (-x) = -ι x := by
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin (d + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (e + 1))) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using h)
  let ι : GeoSphere d → GeoSphere e := fun x =>
    GeoSphere.ofSphere ⟨L x.toSphere.val, by simp⟩
  refine ⟨ι, Isometry.of_dist_eq fun x y => ?_, fun x => Subtype.ext (L.map_neg _)⟩
  rw [GeoSphere.dist_eq_theta, GeoSphere.dist_eq_theta, angle_formula, angle_formula]
  exact congrArg Real.arccos (L.inner_map_map _ _)

/-- **The remark after Theorem 2 of arXiv:1907.06276.** The diameter bound of Theorem 2 also applies
to odd and continuous maps `f : S^{2n} → ℝ^{2kn+2n−1}`, by restriction to the equator
`S^{2n−1} ⊆ S^{2n}`. -/
theorem exists_small_zero_hull_even_sphere (n k : ℕ) (hn : 1 ≤ n)
    (f : C(GeoSphere (2 * n), EuclideanSpace ℝ (Fin (2 * k * n + 2 * n - 1))))
    (hf : ∀ x, f (-x) = -f x) :
    ∃ X : Set (GeoSphere (2 * n)), X.Finite ∧ Metric.diam X ≤ 2 * π * k / (2 * k + 1) ∧
      (0 : EuclideanSpace ℝ (Fin (2 * k * n + 2 * n - 1))) ∈ convexHull ℝ (f '' X) := by
  obtain ⟨ι, hι, hodd⟩ := exists_odd_isometry_geoSphere (show 2 * n - 1 ≤ 2 * n by omega)
  obtain ⟨X, hXf, hXd, h0⟩ := exists_small_zero_hull_odd_sphere n k hn (f.comp ⟨ι, hι.continuous⟩)
    fun x => by simp [hodd, hf]
  refine ⟨ι '' X, hXf.image ι, by rwa [hι.diam_image], ?_⟩
  rwa [image_image]

/-- **Theorem 3** of arXiv:1907.06276. If `f : Sⁿ → ℝⁿ⁺²` is odd and continuous, then there is a
subset `X ⊆ Sⁿ` of diameter at most `r_n` (`TopComb.Rips.simplexAngle n`, the diameter of a
regular `(n+1)`-simplex inscribed in `Sⁿ`) such that `conv(f(X))` contains the origin. -/
theorem exists_zero_hull_at_simplex_angle (n : ℕ)
    (f : C(GeoSphere n, EuclideanSpace ℝ (Fin (n + 2))))
    (hf : ∀ x, f (-x) = -f x) :
    ∃ X : Set (GeoSphere n), X.Finite ∧ Metric.diam X ≤ simplexAngle n ∧
      (0 : EuclideanSpace ℝ (Fin (n + 2))) ∈ convexHull ℝ (f '' X) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x⟩ := (inferInstance : Nonempty (GeoSphere 0))
    refine ⟨{x, -x}, toFinite _, ?_, ?_⟩
    · have hπ : simplexAngle 0 = π := by simp [simplexAngle]
      rw [hπ]
      exact Metric.diam_le_of_forall_dist_le pi_pos.le fun a _ b _ => GeoSphere.dist_le_pi a b
    · have h := convex_convexHull ℝ (f '' {x, -x})
        (subset_convexHull ℝ _ (mem_image_of_mem f (mem_insert x _)))
        (subset_convexHull ℝ _ (mem_image_of_mem f (mem_insert_of_mem x rfl)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rwa [hf, smul_neg, add_neg_cancel] at h
  · obtain ⟨A, hA, h0⟩ := exists_finset_diam_le_of_cnk_le (simplexAngle_lt_pi hn)
      (cnk_succ_succ_eq_simplexAngle n).le f hf
    exact ⟨A, A.finite_toSet, hA, h0⟩

/-- Lovász's bound for a set of the geodesic sphere: if `diam X < r_n`, the origin is not in the
convex hull of `X ⊆ Sⁿ ⊆ ℝⁿ⁺¹`. -/
theorem zero_notMem_convexHull_inclusion (n : ℕ) {X : Set (GeoSphere n)}
    (hX : Metric.diam X < simplexAngle n) :
    (0 : EuclideanSpace ℝ (Fin (n + 1))) ∉
      convexHull ℝ ((fun x : GeoSphere n => x.toSphere.val) '' X) := by
  refine zero_notMem_convexHull_of_inner ?_ ?_
  · rintro _ ⟨x, -, rfl⟩
    simp
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    by_contra hle
    have hθ : dist x y < simplexAngle n := (dist_le_diam_geoSphere hx hy).trans_lt hX
    rw [GeoSphere.dist_eq_theta, angle_formula, simplexAngle] at hθ
    exact hθ.not_ge (Real.arccos_le_arccos (not_lt.mp hle))

/-- **Sharpness of Theorem 3 of arXiv:1907.06276** (Lovász): the standard inclusion `f : Sⁿ ↪ ℝⁿ⁺¹`
is odd and satisfies `0 ∉ conv(f(X))` for all `X ⊆ Sⁿ` of diameter less than `r_n`. -/
theorem inclusion_avoids_zero_below_simplex_angle (n : ℕ) :
    (∀ x : GeoSphere n, (-x).toSphere.val = -x.toSphere.val) ∧
      ∀ X : Set (GeoSphere n), Metric.diam X < simplexAngle n →
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∉
          convexHull ℝ ((fun x : GeoSphere n => x.toSphere.val) '' X) :=
  ⟨fun _ => rfl, fun _ hX => zero_notMem_convexHull_inclusion n hX⟩

/-- An injective linear map does not move the origin into a convex hull. -/
theorem zero_notMem_convexHull_image_of_injective {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (hL : Function.Injective L) {s : Set E}
    (hs : (0 : E) ∉ convexHull ℝ s) : (0 : F) ∉ convexHull ℝ (L '' s) := by
  rw [← L.image_convexHull]
  rintro ⟨y, hy, hy0⟩
  rw [← L.map_zero] at hy0
  exact hs (hL hy0 ▸ hy)

/-- **Sharpness of Theorem 3 of arXiv:1907.06276** for maps to `ℝⁿ⁺²`: the inclusion
`Sⁿ ↪ ℝⁿ⁺¹ ⊆ ℝⁿ⁺²` is odd and continuous, and `0 ∉ conv(f(X))` for all `X ⊆ Sⁿ` of diameter less
than `r_n`. -/
theorem exists_odd_map_avoiding_zero_below_simplex_angle (n : ℕ) :
    ∃ f : C(GeoSphere n, EuclideanSpace ℝ (Fin (n + 2))), (∀ x, f (-x) = -f x) ∧
      ∀ X : Set (GeoSphere n), Metric.diam X < simplexAngle n →
        (0 : EuclideanSpace ℝ (Fin (n + 2))) ∉ convexHull ℝ (f '' X) := by
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2))) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simp)
  let f : C(GeoSphere n, EuclideanSpace ℝ (Fin (n + 2))) :=
    ⟨fun x => L x.toSphere.val, L.continuous.comp (continuous_subtype_val.comp
      (GeoSphere.homeomorph n).continuous)⟩
  refine ⟨f, fun x => L.map_neg _, fun X hX => ?_⟩
  have h := zero_notMem_convexHull_image_of_injective L.toLinearMap L.injective
    (zero_notMem_convexHull_inclusion n hX)
  rwa [image_image] at h

/-- The symmetric moment curve `sm_{2k}` on the geodesic circle: the point `(cos t, sin t)` goes to
`(cos t, sin t, cos 3t, sin 3t, …, cos (2k−1)t, sin (2k−1)t)`
(`TopComb.Circle.smOnCircle`, `symMomentGeo_circlePoint`). -/
def symMomentGeo (k : ℕ) : C(GeoSphere 1, EuclideanSpace ℝ (Fin (2 * k))) :=
  ⟨fun x => WithLp.toLp 2 (smOnCircle k x.toSphere),
    (PiLp.continuous_toLp 2 _).comp ((smOnCircle k).continuous.comp
      (GeoSphere.homeomorph 1).continuous)⟩

theorem symMomentGeo_circlePoint (k : ℕ) (t : ℝ) :
    symMomentGeo k (GeoSphere.ofSphere (circlePoint t)) = symTrigMoment k t := by
  change WithLp.toLp 2 (smOnCircle k (circlePoint t)) = _
  rw [smOnCircle_circlePoint, WithLp.toLp_ofLp]

theorem symMomentGeo_neg (k : ℕ) (x : GeoSphere 1) : symMomentGeo k (-x) = -symMomentGeo k x := by
  change WithLp.toLp 2 (smOnCircle k (-x.toSphere)) = _
  rw [smOnCircle_neg]
  rfl

/-- **Theorem 5** of arXiv:1907.06276 (in the library, by a different argument) for subsets of the
geodesic circle: if `diam(X) < 2πk/(2k+1)`, then `conv(sm_{2k}(X))` does not contain the
origin. -/
theorem zero_notMem_convexHull_symMomentGeo (k : ℕ) {X : Set (GeoSphere 1)}
    (hX : Metric.diam X < 2 * π * k / (2 * k + 1)) :
    (0 : EuclideanSpace ℝ (Fin (2 * k))) ∉ convexHull ℝ (symMomentGeo k '' X) := by
  have himage : symMomentGeo k '' X =
      symTrigMoment k '' {t | GeoSphere.ofSphere (circlePoint t) ∈ X} := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t, ht⟩ := circlePoint_surjective x.toSphere
      refine ⟨t, ?_, ?_⟩
      · change circlePoint t ∈ X
        rw [ht]
        exact hx
      · rw [← symMomentGeo_circlePoint, ht]
        rfl
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ht, symMomentGeo_circlePoint k t⟩
  rw [himage]
  exact zero_notMem_convexHull_symTrigMoment fun s hs t ht =>
    (dist_le_diam_geoSphere hs ht).trans_lt hX

/-- **Sharpness of Theorem 1 of arXiv:1907.06276** for maps to `ℝ^{2k}`: `sm_{2k} : S¹ → ℝ^{2k}` is
odd and continuous, and the convex hull of the image of every set of diameter less than `2πk/(2k+1)`
misses the origin (Theorem 5). -/
theorem symMomentGeo_avoids_zero_below_critical_scale (k : ℕ) :
    (∀ x, symMomentGeo k (-x) = -symMomentGeo k x) ∧
      ∀ X : Set (GeoSphere 1), Metric.diam X < 2 * π * k / (2 * k + 1) →
        (0 : EuclideanSpace ℝ (Fin (2 * k))) ∉ convexHull ℝ (symMomentGeo k '' X) :=
  ⟨symMomentGeo_neg k, fun _ hX => zero_notMem_convexHull_symMomentGeo k hX⟩

/-- **Sharpness of Theorem 1 of arXiv:1907.06276**: the odd continuous map
`sm_{2k} : S¹ → ℝ^{2k} ⊆ ℝ^{2k+1}` has the convex hull of the image of every set of diameter less
than `2πk/(2k+1)` missing the origin, so the bound `2πk/(2k+1)` of Theorem 1 cannot be lowered. -/
theorem exists_odd_map_avoiding_zero_below_circle_scale (k : ℕ) :
    ∃ f : C(GeoSphere 1, EuclideanSpace ℝ (Fin (2 * k + 1))), (∀ x, f (-x) = -f x) ∧
      ∀ X : Set (GeoSphere 1), Metric.diam X < 2 * π * k / (2 * k + 1) →
        (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) ∉ convexHull ℝ (f '' X) := by
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin (2 * k)) →ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * k + 1))) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simp)
  refine ⟨⟨fun x => L (symMomentGeo k x), L.continuous.comp (symMomentGeo k).continuous⟩,
    fun x => by simp [symMomentGeo_neg], fun X hX => ?_⟩
  have h := zero_notMem_convexHull_image_of_injective L.toLinearMap L.injective
    (zero_notMem_convexHull_symMomentGeo k hX)
  rwa [image_image] at h

end TopComb.CircleThickening
