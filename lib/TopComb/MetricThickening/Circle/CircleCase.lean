module

public import TopComb.MetricThickening.Circle.Inclusion
public import TopComb.MetricThickening.Circle.BoundaryRep

@[expose] public section

/-!
# The case `k = 1`: the orbitope `B_2` is the unit disk

For `k = 1` the curve `sm_2` is the inclusion of `S¹` into `ℝ²` (`symMomentGeo_one`), so
`B_2 = conv(S¹)` is the closed unit disk (`orbitope_one`) and `∂B_2` is the unit circle
(`frontier_orbitope_one`). By Corollary 12 for `k = 1` the only finitely supported law `μ` on
`S¹` with `sm_2(μ)` a point `x` of `∂B_2` is a Dirac mass (`rep_eq_dirac_of_mem_frontier_one`),
namely the Dirac mass at `x` (`eq_dirac_of_smLaw_one_mem_sphere`). Hence `ι(x) = δ_x` on `∂B_2`
(`iota_one`), `sm_2(ι(x)) = x` (`smExt_iota_one`), and `ι : ∂B_2 → VR^m(S¹; r)` is continuous
for every `r ≥ 0` (`continuous_iotaAt_one`, Lemma 20 for `k = 1`).
-/

noncomputable section

namespace TopComb.CircleThickening

open TopComb TopComb.Rips TopComb.Circle Real Set Topology Metric

/-- `sm_2 : S¹ → ℝ²` is the inclusion of the unit circle. -/
theorem symMomentGeo_one (x : GeoSphere 1) :
    symMomentGeo 1 x = (x.toSphere : EuclideanSpace ℝ (Fin 2)) := by
  ext i
  fin_cases i <;> simp [symMomentGeo, smOnCircle]

/-- The point of `S¹` given by a unit vector of `ℝ²`. -/
def circleOfSphere (x : EuclideanSpace ℝ (Fin (2 * 1))) (hx : x ∈ sphere (0 : _) 1) :
    GeoSphere 1 :=
  GeoSphere.ofSphere ⟨x, hx⟩

@[simp] theorem symMomentGeo_circleOfSphere (x : EuclideanSpace ℝ (Fin (2 * 1)))
    (hx : x ∈ sphere (0 : _) 1) : symMomentGeo 1 (circleOfSphere x hx) = x := by
  rw [symMomentGeo_one]
  rfl

theorem range_symMomentGeo_one :
    range (symMomentGeo 1) = sphere (0 : EuclideanSpace ℝ (Fin (2 * 1))) 1 := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    rw [symMomentGeo_one]
    exact x.toSphere.2
  · intro hv
    exact ⟨circleOfSphere v hv, symMomentGeo_circleOfSphere v hv⟩

/-- `B_2` is the closed unit disk. -/
theorem orbitope_one : orbitope 1 = closedBall (0 : EuclideanSpace ℝ (Fin (2 * 1))) 1 := by
  rw [orbitope, ← range_symMomentGeo, range_symMomentGeo_one, convexHull_sphere_eq_closedBall]

/-- `∂B_2` is the unit circle. -/
theorem frontier_orbitope_one :
    frontier (orbitope 1) = sphere (0 : EuclideanSpace ℝ (Fin (2 * 1))) 1 := by
  rw [orbitope_one, frontier_closedBall _ one_ne_zero]

/-- The only finitely supported law `μ` on `S¹` with `sm_2(μ)` a point `x` of `∂B_2` is the Dirac
mass at `x` (from `rep_eq_dirac_of_mem_frontier_one`). -/
theorem eq_dirac_of_smLaw_one_mem_sphere {x : EuclideanSpace ℝ (Fin (2 * 1))}
    (hx : x ∈ sphere (0 : _) 1) {μ : FiniteProbability (GeoSphere 1)} (hμ : smLaw 1 μ = x) :
    μ = FiniteProbability.dirac (circleOfSphere x hx) := by
  obtain ⟨y, rfl⟩ := rep_eq_dirac_of_mem_frontier_one (frontier_orbitope_one ▸ hx) hμ
  rw [smLaw_dirac, symMomentGeo_one] at hμ
  congr 1
  exact Subtype.ext hμ

/-- On `∂B_2` the map `ι` is the Dirac embedding. -/
theorem iota_one {x : EuclideanSpace ℝ (Fin (2 * 1))} (hx : x ∈ frontier (orbitope 1)) :
    iota 1 x = MetricThickening.dirac (faceScale_nonneg 1)
      (circleOfSphere x (frontier_orbitope_one ▸ hx)) := by
  refine iota_eq_of_unique (by rw [smExt_dirac, symMomentGeo_circleOfSphere]) fun ν hν => ?_
  apply MetricThickening.toFiniteProbability_injective
  exact eq_dirac_of_smLaw_one_mem_sphere _ hν

theorem smExt_iota_one {x : EuclideanSpace ℝ (Fin (2 * 1))} (hx : x ∈ frontier (orbitope 1)) :
    smExt 1 (iota 1 x) = x := by
  rw [iota_one hx, smExt_dirac, symMomentGeo_circleOfSphere]

theorem continuous_circleOfSphere :
    Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin (2 * 1))) 1 =>
      circleOfSphere x.1 x.2 :=
  (GeoSphere.homeomorph 1).symm.continuous

theorem continuousOn_iota_one : ContinuousOn (iota 1) (frontier (orbitope 1)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (frontier (orbitope 1)).domRestrict (iota 1) = fun x =>
      MetricThickening.dirac (faceScale_nonneg 1)
        (circleOfSphere x.1 (frontier_orbitope_one ▸ x.2)) := by
    funext x
    exact iota_one x.2
  rw [h]
  have hc : Continuous fun x : frontier (orbitope 1) =>
      circleOfSphere x.1 (frontier_orbitope_one ▸ x.2) :=
    continuous_circleOfSphere.comp
      (continuous_subtype_val.subtype_mk fun x => frontier_orbitope_one ▸ x.2)
  exact (MetricThickening.isometry_dirac _).continuous.comp hc

/-- **Lemma 20 for `k = 1`** of arXiv:1907.06276: for `r ≥ 0 = 2π(k−1)/(2k−1)` the map
`ι : ∂B_2 → VR^m(S¹; r)` is continuous. -/
theorem continuous_iotaAt_one {r : ℝ} (hr : faceScale 1 ≤ r) :
    Continuous fun x : frontier (orbitope 1) => iotaAt 1 hr x :=
  (isometry_widenScale hr).continuous.comp
    (continuousOn_iota_one.comp_continuous continuous_subtype_val fun x => x.2)

end TopComb.CircleThickening
