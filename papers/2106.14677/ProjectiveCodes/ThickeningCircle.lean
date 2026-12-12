module

public import ProjectiveCodes.Thickening
public import ProjectiveCodes.Moments
public import TopComb.MetricThickening.Positive

@[expose] public section

/-!
# Odd maps from metric thickenings of the circle

Lemma 2.2 of arXiv:2106.14677: for `δ < 2πk/(2k+1)` there is a continuous odd map
`S¹_δ → S^{2k−1}`. The symmetric trigonometric moment curve `SM_{2k}` is a bounded continuous odd
map on the circle; by Lemma 2.1 the convex hull of its values on a set of diameter at most `δ`
misses the origin, so its linear extension to `S¹_δ` does not vanish and normalizes to the odd
map.
-/

noncomputable section

open Real TopComb TopComb.Rips TopComb.Circle

namespace ProjectiveCodes

/-- `SM_{2k}` on the geodesic circle, with values in `ℝ^{2k}`. -/
def smOnGeoCircle (k : ℕ) : C(GeoSphere 1, EuclideanSpace ℝ (Fin (2 * k))) :=
  ⟨fun x => WithLp.toLp 2 (smOnCircle k x.toSphere),
    (PiLp.continuous_toLp 2 _).comp (smOnCircle k).continuous⟩

/-- Lemma 2.2 of arXiv:2106.14677: for `δ < 2πk/(2k+1)` there is a continuous odd map from the
metric thickening `S¹_δ` to the sphere `S^{2k−1}`, the unit sphere of `ℝ^{2k}`. -/
theorem lemma_2_2 {k : ℕ} (_hk : 1 ≤ k) {δ : ℝ} (hδ : δ < 2 * π * k / (2 * k + 1)) :
    OddSphereMap (sphereInv 1 δ) (2 * k) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (smOnGeoCircle k).continuous.continuousOn
  apply MetricThickening.oddSphereMap_of_zero_notMem_convexHull GeoSphere.isometry_neg
    (smOnGeoCircle k) ⟨C, fun x => hC x (Set.mem_univ x)⟩
  · intro x
    change WithLp.toLp 2 (smOnCircle k (-x.toSphere)) = -WithLp.toLp 2 (smOnCircle k x.toSphere)
    rw [smOnCircle_neg]
    rfl
  · intro A hA h0
    let X : Set ℝ := {t | GeoSphere.ofSphere (circlePoint t) ∈ A}
    refine lemma_2_1 X (fun s hs t ht => (hA _ hs _ ht).trans_lt hδ) (convexHull_mono ?_ h0)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht⟩ := circlePoint_surjective x.toSphere
    refine ⟨t, show GeoSphere.ofSphere (circlePoint t) ∈ A by rwa [ht], ?_⟩
    change symTrigMoment k t = WithLp.toLp 2 (smOnCircle k x.toSphere)
    rw [← ht, smOnCircle_circlePoint]

end ProjectiveCodes
