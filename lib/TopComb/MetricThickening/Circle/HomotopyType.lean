module

public import TopComb.MetricThickening.Circle.CircleDiameter
public import TopComb.MetricThickening.Circle.SphereRetract
public import TopComb.MetricThickening.LinearHomotopy
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-!
# Corollary 21, Theorem 23 and the homotopy type of `VR^m(S¹; r)` for `r < 2π/3`

Let `2π(k−1)/(2k−1) ≤ r < 2πk/(2k+1)`, `k ≥ 1`. The arguments of Corollary 21 and Theorem 23
are proved for every `k` for which `ι : ∂B_{2k} → VR^m(S¹; r)` is continuous (Lemma 20) and
`sm_{2k}(ι(x)) = x` on `∂B_{2k}` (Corollary 12). Then `p ∘ sm_{2k} ∘ ι` is the identity of
`∂B_{2k} ≅ S^{2k−1}`, so `S^{2k−1}` is a retract of `VR^m(S¹; r)`, and

* `H_{2k−1}`, `H^{2k−1}` (integral singular homology and cohomology) and `π_{2k−1}` of
  `VR^m(S¹; r)` are nontrivial (`nontrivial_groups_of_iota`);
* if Conjecture 22 holds at `r`, then `ι ∘ p ∘ sm_{2k}` is homotopic to the identity by the
  linear homotopy, so `VR^m(S¹; r) ≃ S^{2k−1}` (`homotopyEquiv_of_diameterConditionAt`,
  `sphereHomotopyType_of_diameterCondition`).

For `k = 1` both conditions on `ι` are proved (`continuousOn_iota_one`, `smExt_iota_one`), which
gives Corollary 21 and Theorem 23 for `k = 1` (`nontrivial_groups_circle_below_two_pi_div_three`,
`circleHomotopyType_of_diameterCondition`). With Conjecture 22 for `k = 1` (`diameterCondition_one`)
this proves `VR^m(S¹; r) ≃ S¹` for `0 ≤ r < 2π/3` (`vrm_lt_two_pi_div_three`).
-/

noncomputable section

namespace TopComb.CircleThickening

open TopComb TopComb.Rips Real Set CategoryTheory Limits

/-- `S¹` with the geodesic metric is path-connected. -/
theorem pathConnectedSpace_geoSphere_one : PathConnectedSpace (GeoSphere 1) := by
  have : PathConnectedSpace (Examples.Sphere 1) := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one)
  exact (GeoSphere.homeomorph 1).symm.pathConnectedSpace

/-- `VR^m(S¹; r)` is path-connected for `r ≥ 0`. -/
theorem pathConnectedSpace_vrm {r : ℝ} (hr : 0 ≤ r) :
    PathConnectedSpace (MetricThickening (GeoSphere 1) r) :=
  haveI := pathConnectedSpace_geoSphere_one
  MetricThickening.pathConnectedSpace hr

/-- `ι : ∂B_{2k} → VR^m(S¹; r)` as a continuous map, when `ι` is continuous on `∂B_{2k}`. -/
def iotaMap (k : ℕ) {r : ℝ} (hr' : faceScale k ≤ r)
    (hι : ContinuousOn (iota k) (frontier (orbitope k))) :
    C(frontier (orbitope k), MetricThickening (GeoSphere 1) r) where
  toFun x := iotaAt k hr' x
  continuous_toFun := (isometry_widenScale hr').continuous.comp
    (hι.comp_continuous continuous_subtype_val fun x => x.2)

/-- `p ∘ sm_{2k} ∘ ι` is the identity of `∂B_{2k}`. -/
theorem smProj_comp_iotaMap (k : ℕ) {r : ℝ} (hr : r < 2 * π * k / (2 * k + 1))
    (hr' : faceScale k ≤ r) (hι : ContinuousOn (iota k) (frontier (orbitope k)))
    (hsm : ∀ x ∈ frontier (orbitope k), smExt k (iota k x) = x) :
    (smProj k hr).comp (iotaMap k hr' hι) = ContinuousMap.id _ := by
  ext1 x
  exact Subtype.ext (smProj_iotaAt k hr hr' x.2 (hsm x x.2))

/-- The argument of Corollary 21 of arXiv:1907.06276: if `ι` is continuous on `∂B_{2k}` and
`sm_{2k} ∘ ι = id` there, then for `2π(k−1)/(2k−1) ≤ r < 2πk/(2k+1)` the groups
`H_{2k−1}(VR^m(S¹; r); ℤ)`, `H^{2k−1}(VR^m(S¹; r); ℤ)` and `π_{2k−1}(VR^m(S¹; r), μ)` (every base
point `μ`) are nontrivial. -/
theorem nontrivial_groups_of_iota {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr' : faceScale k ≤ r)
    (hr : r < 2 * π * k / (2 * k + 1)) (hι : ContinuousOn (iota k) (frontier (orbitope k)))
    (hsm : ∀ x ∈ frontier (orbitope k), smExt k (iota k x) = x) :
    ¬ IsZero (intHomology (2 * k - 1) (MetricThickening (GeoSphere 1) r)) ∧
      ¬ IsZero (intCohomology (2 * k - 1) (MetricThickening (GeoSphere 1) r)) ∧
      ∀ μ : MetricThickening (GeoSphere 1) r,
        Nontrivial (HomotopyGroup (Fin (2 * k - 1)) (MetricThickening (GeoSphere 1) r) μ) := by
  obtain ⟨e⟩ := nonempty_frontier_orbitope_homeomorph_sphere hk
  obtain ⟨hH, hC, hπ⟩ := nontrivial_of_sphere_retract (by omega) e (iotaMap k hr' hι)
    (smProj k hr) (smProj_comp_iotaMap k hr hr' hι hsm)
  refine ⟨hH, hC, fun μ => ?_⟩
  have := pathConnectedSpace_vrm ((faceScale_nonneg k).trans hr')
  have := hπ (smProj k hr μ)
  exact (TauCeti.homotopyGroupEquivOfPath (N := Fin (2 * k - 1))
    (PathConnectedSpace.somePath (iotaMap k hr' hι (smProj k hr μ)) μ)).symm.nontrivial

/-- The law `ι(p(sm_{2k}(μ)))` of Conjecture 22 of arXiv:1907.06276 satisfies the relational form of
Conjecture 22 whenever `sm_{2k} ∘ ι = id` on `∂B_{2k}`, so `DiameterConditionAt` gives the printed
statement. -/
theorem diam_union_iota_eq {k : ℕ} {r : ℝ} (hr : r < 2 * π * k / (2 * k + 1))
    (hsm : ∀ x ∈ frontier (orbitope k), smExt k (iota k x) = x) (h : DiameterConditionAt k r)
    (μ : MetricThickening (GeoSphere 1) r) :
    Metric.diam ((↑μ.weights.support : Set (GeoSphere 1)) ∪
        ↑(iota k (radialProj k (smExt k μ))).weights.support) =
      Metric.diam (↑μ.weights.support : Set (GeoSphere 1)) :=
  h μ _ (hsm _ (radialProj_mem_frontier (smExt_ne_zero k hr μ)))

/-- The argument of Theorem 23 of arXiv:1907.06276: if `ι` is continuous on `∂B_{2k}`,
`sm_{2k} ∘ ι = id` there and Conjecture 22 holds at `r`, `2π(k−1)/(2k−1) ≤ r < 2πk/(2k+1)`, then
`VR^m(S¹; r) ≃ S^{2k−1}`. The homotopy from the identity to `ι ∘ p ∘ sm_{2k}` is the linear
homotopy. -/
theorem homotopyEquiv_of_diameterConditionAt {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr' : faceScale k ≤ r)
    (hr : r < 2 * π * k / (2 * k + 1)) (hι : ContinuousOn (iota k) (frontier (orbitope k)))
    (hsm : ∀ x ∈ frontier (orbitope k), smExt k (iota k x) = x) (h : DiameterConditionAt k r) :
    Nonempty (ContinuousMap.HomotopyEquiv (MetricThickening (GeoSphere 1) r)
      (Examples.Sphere (2 * k - 1))) := by
  obtain ⟨e⟩ := nonempty_frontier_orbitope_homeomorph_sphere hk
  let F := smProj k hr
  let G := iotaMap k hr' hι
  have hcompat : ∀ μ, MetricThickening.Compatible (ContinuousMap.id _ μ) (G.comp F μ) := by
    intro μ a ha b hb
    have hd := diam_union_iota_eq hr hsm h μ
    have hbdd : Bornology.IsBounded ((↑μ.weights.support : Set (GeoSphere 1)) ∪
        ↑(iota k (radialProj k (smExt k μ))).weights.support) :=
      (μ.weights.support.finite_toSet.union
        (iota k (radialProj k (smExt k μ))).weights.support.finite_toSet).isBounded
    calc dist a b ≤ Metric.diam ((↑μ.weights.support : Set (GeoSphere 1)) ∪
          ↑(iota k (radialProj k (smExt k μ))).weights.support) :=
          Metric.dist_le_diam_of_mem hbdd ha hb
      _ = Metric.diam (↑μ.weights.support : Set (GeoSphere 1)) := hd
      _ ≤ r := diam_support_le μ
  let E : ContinuousMap.HomotopyEquiv (MetricThickening (GeoSphere 1) r) (frontier (orbitope k)) :=
    { toFun := F
      invFun := G
      left_inv := ⟨(MetricThickening.linearHomotopy _ _ hcompat).symm⟩
      right_inv := by
        rw [smProj_comp_iotaMap k hr hr' hι hsm] }
  exact ⟨E.trans e.toHomotopyEquiv⟩

/-- The argument of Theorem 23 of arXiv:1907.06276: if `ι` is continuous on `∂B_{2k}` and
`sm_{2k} ∘ ι = id` there, then Conjecture 22 for `k` implies Conjecture 6 for `k`. -/
theorem sphereHomotopyType_of_diameterCondition {k : ℕ} (hk : 1 ≤ k)
    (hι : ContinuousOn (iota k) (frontier (orbitope k)))
    (hsm : ∀ x ∈ frontier (orbitope k), smExt k (iota k x) = x) (h : DiameterCondition k) :
    SphereHomotopyType k := fun r hlo hhi =>
  homotopyEquiv_of_diameterConditionAt hk hlo hhi hι hsm (h r hlo hhi)

/-- **Corollary 21 for `k = 1`** of arXiv:1907.06276: for `0 ≤ r < 2π/3` the groups
`H₁(VR^m(S¹; r); ℤ)`, `H¹(VR^m(S¹; r); ℤ)` and `π₁(VR^m(S¹; r), μ)` (every base point `μ`) are
nontrivial. -/
theorem nontrivial_groups_circle_below_two_pi_div_three {r : ℝ} (h0 : 0 ≤ r) (hr : r < 2 * π / 3) :
    ¬ IsZero (intHomology 1 (MetricThickening (GeoSphere 1) r)) ∧
      ¬ IsZero (intCohomology 1 (MetricThickening (GeoSphere 1) r)) ∧
      ∀ μ : MetricThickening (GeoSphere 1) r,
        Nontrivial (HomotopyGroup (Fin 1) (MetricThickening (GeoSphere 1) r) μ) :=
  nontrivial_groups_of_iota le_rfl (by rw [faceScale_one]; exact h0)
    (by norm_num; linarith) continuousOn_iota_one fun _ hx => smExt_iota_one hx

/-- **Theorem 23 for `k = 1`** of arXiv:1907.06276: Conjecture 22 for `k = 1` implies
Conjecture 6 for `k = 1`. -/
theorem circleHomotopyType_of_diameterCondition (h : DiameterCondition 1) : SphereHomotopyType 1 :=
  sphereHomotopyType_of_diameterCondition le_rfl continuousOn_iota_one
    (fun _ hx => smExt_iota_one hx) h

/-- **The remark after Theorem 23** of arXiv:1907.06276: `VR^m(S¹; r) ≃ S¹` for
`0 ≤ r < 2π/3`. -/
theorem vrm_lt_two_pi_div_three {r : ℝ} (h0 : 0 ≤ r) (hr : r < 2 * π / 3) :
    Nonempty (ContinuousMap.HomotopyEquiv (MetricThickening (GeoSphere 1) r) (Examples.Sphere 1)) :=
  circleHomotopyType_of_diameterCondition diameterCondition_one r
    (by norm_num; exact h0) (by norm_num; linarith)

end TopComb.CircleThickening
