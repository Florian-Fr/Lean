module

public import TopComb.MetricThickening.Realization
public import TopComb.MetricThickening.Positive
public import TopComb.Rips.Critical.CircleUpper
public import TopComb.Circle.TrigMoment

@[expose] public section

/-!
# The antipodal involution of sphere thickenings, and the thickening of the circle

* `TopComb.MetricThickening.sphereInv d δ`: the involution `μ ↦ (−1)_*μ` of the Vietoris–Rips
  metric thickening `S^d_δ = MetricThickening (GeoSphere d) δ`.
* `TopComb.MetricThickening.oddSphereMap_circle`: **Lemma 2.2 of arXiv:2106.14677**: for
  `δ < 2πk/(2k+1)` there is a continuous odd map `S¹_δ → S^{2k−1}`, the linear extension of the
  symmetric trigonometric moment curve `SM_{2k}`, normalized; through Lemma 2.1 there
  (`TopComb.Circle.zero_notMem_convexHull_symTrigMoment`). H. Adams, J. Bush, F. Frick, *The
  topology of projective codes and the distribution of zeros of odd maps*, arXiv:2106.14677.
* `TopComb.MetricThickening.coindexGE_circle`: for `2πk/(2k+1) < δ < π` there is an odd map
  `S^{2k+1} → S¹_δ`, from the Vietoris–Rips complex (Theorem 5.1 of arXiv:2301.00246) through
  the comparison map `VR(S¹; δ) → S¹_δ`.
-/

noncomputable section

open Real TopComb.Rips TopComb.Circle

namespace TopComb.MetricThickening

/-- The antipodal involution `μ ↦ (−1)_*μ` of the metric thickening `S^d_δ`. -/
def sphereInv (d : ℕ) (δ : ℝ) :
    MetricThickening (GeoSphere d) δ → MetricThickening (GeoSphere d) δ :=
  map (fun x : GeoSphere d => -x) (fun x y => (GeoSphere.dist_neg_neg x y).le)

theorem sphereInv_involutive (d : ℕ) (δ : ℝ) : Function.Involutive (sphereInv d δ) :=
  involutive_map _ _ neg_neg

theorem continuous_sphereInv (d : ℕ) (δ : ℝ) : Continuous (sphereInv d δ) :=
  continuous_map _ _

/-- The symmetric trigonometric moment curve `SM_{2k}` on the geodesic circle. -/
def smOnGeoCircle (k : ℕ) : C(GeoSphere 1, EuclideanSpace ℝ (Fin (2 * k))) :=
  ⟨fun x => WithLp.toLp 2 (smOnCircle k x.toSphere),
    (PiLp.continuous_toLp 2 _).comp (smOnCircle k).continuous⟩

/-- **Lemma 2.2 of arXiv:2106.14677**: for `δ < 2πk/(2k+1)` there is a continuous odd map from
the metric thickening `S¹_δ` to the unit sphere `S^{2k−1}` of `ℝ^{2k}`. -/
theorem oddSphereMap_circle {k : ℕ} {δ : ℝ} (hδ : δ < 2 * π * k / (2 * k + 1)) :
    OddSphereMap (sphereInv 1 δ) (2 * k) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (smOnGeoCircle k).continuous.continuousOn
  apply oddSphereMap_of_zero_notMem_convexHull GeoSphere.isometry_neg
    (smOnGeoCircle k) ⟨C, fun x => hC x (Set.mem_univ x)⟩
  · intro x
    change WithLp.toLp 2 (smOnCircle k (-x.toSphere)) = -WithLp.toLp 2 (smOnCircle k x.toSphere)
    rw [smOnCircle_neg]
    rfl
  · intro A hA h0
    let X : Set ℝ := {t | GeoSphere.ofSphere (circlePoint t) ∈ A}
    refine zero_notMem_convexHull_symTrigMoment (X := X)
      (fun s hs t ht => (hA _ hs _ ht).trans_lt hδ) (convexHull_mono ?_ h0)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht⟩ := circlePoint_surjective x.toSphere
    refine ⟨t, show GeoSphere.ofSphere (circlePoint t) ∈ A by rwa [ht], ?_⟩
    change symTrigMoment k t = WithLp.toLp 2 (smOnCircle k x.toSphere)
    rw [← ht, smOnCircle_circlePoint]

/-- **The coindex of the thickening of the circle**: for `2πk/(2k+1) < δ < π` there is an odd
map `S^{2k+1} → S¹_δ`, from the coindex of `VR(S¹; δ)` (Theorem 5.1 of arXiv:2301.00246). -/
theorem coindexGE_circle {k : ℕ} {δ : ℝ} (hδ : 2 * π * k / (2 * k + 1) < δ) (hπ : δ < π) :
    CoindexGE (sphereInv 1 δ) (2 * k + 1) := by
  have hcrit : cnk 1 (2 * k + 1) < δ := (cnk_circle_odd_le k).trans_lt hδ
  exact coindexGE_thickening 1 hπ ((cnk_nonneg 1 (2 * k + 1)).trans hcrit.le)
    (coindex_of_cnk_lt hcrit hπ)

end TopComb.MetricThickening
