module

public import ProjectiveCodes.Thickening
public import ProjectiveCodes.Moments
public import TopComb.Index.Cohomological
public import TopComb.MetricThickening.Positive
public import TopComb.OddMaps.LatticeCodes
public import TopComb.Rips.Critical.CircleUpper

@[expose] public section

/-!
# Odd maps from metric thickenings of the circle

Lemma 2.2 of arXiv:2106.14677: for `δ < 2πk/(2k+1)` there is a continuous odd map
`S¹_δ → S^{2k−1}`. The symmetric trigonometric moment curve `SM_{2k}` is a bounded continuous odd
map on the circle; by Lemma 2.1 the convex hull of its values on a set of diameter at most `δ`
misses the origin, so its linear extension to `S¹_δ` does not vanish and normalizes to the odd
map.

The bound is optimal: for `δ ≥ 2πk/(2k+1)`, equally spaced projective lines and Theorem 2 give an
odd map `S^{2k} → S¹_δ`. An odd map `S¹_δ → S^{2k−1}` would contradict the cohomological index
bounds. For `2πk/(2k+1) < δ < π`, the circle Rips bound gives coindex at least `2k+1`; together
with Lemma 2.2, this gives the increase by two across each critical value described in Section 5
of arXiv:2106.14677.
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

/-- The optimality claim following Lemma 2.2 of arXiv:2106.14677: at or above the critical
scale, there is no continuous odd map from `S¹_δ` to `S^{2k−1}`. -/
theorem lemma_2_2_optimal {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (hδ : 2 * π * k / (2 * k + 1) ≤ δ) :
    ¬ OddSphereMap (sphereInv 1 δ) (2 * k) := by
  intro hmap
  have hcode : π - OddMaps.projCode 1 (2 * k + 1) ≤ δ := by
    calc
      π - OddMaps.projCode 1 (2 * k + 1) ≤ π - π / ((2 * k + 1 : ℕ) : ℝ) :=
        sub_le_sub_left (OddMaps.projCode_circle (m := 2 * k + 1) (by omega)) _
      _ = 2 * π * k / (2 * k + 1) := by
        have hden : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp [hden]
        ring
      _ ≤ δ := hδ
  have hco := theorem_2 (d := 1) (n := 2 * k) (by omega) (by omega) hcode
  have hc : Continuous (sphereInv 1 δ) := MetricThickening.continuous_map _ _
  exact not_lt_of_ge (hco.le_cohomIndex (sphereInv_involutive 1 δ) hc hmap.ne_fixed)
    (hmap.cohomIndex_lt (sphereInv_involutive 1 δ) hc)

/-- The index jump described in Section 5 of arXiv:2106.14677: strictly above the circle
critical scale and below `π`, the coindex of `S¹_δ` is at least `2k+1`. -/
theorem circle_coindexGE_odd {k : ℕ} {δ : ℝ}
    (hδ : 2 * π * k / (2 * k + 1) < δ) (hπ : δ < π) :
    CoindexGE (sphereInv 1 δ) (2 * k + 1) := by
  have hcrit : cnk 1 (2 * k + 1) < δ := (cnk_circle_odd_le k).trans_lt hδ
  exact coindexGE_thickening 1 hπ ((cnk_nonneg 1 (2 * k + 1)).trans hcrit.le)
    (coindex_of_cnk_lt hcrit hπ)

end ProjectiveCodes
