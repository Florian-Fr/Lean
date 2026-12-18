module

public import TopComb.MetricThickening.Circle.CaseTwo

@[expose] public section

/-!
# Every `k`: Lemma 20, Corollary 21 and Theorem 23

With Corollary 12 for every `k` (`exists_vertices_properFace`), every boundary point `x` of
`B_{2k}`, `k ≥ 1`, is `sm_{2k}(μ)` for exactly one finitely supported law `μ` on `S¹`, and its
support has diameter at most `2π(k−1)/(2k−1)` (`exists_unique_rep_of_mem_frontier`,
`dist_le_of_mem_support_rep`). Hence `ι(x)` is that law and `sm_{2k}(ι(x)) = x`
(`smExt_iota_of_mem_frontier`).

**Lemma 20** (`continuousOn_iota`, `continuous_iotaAt`). As in the paper, `ι` is the inverse of a
continuous bijection from a compact space onto the Hausdorff space `∂B_{2k}`: the set `ι(∂B_{2k})`
of laws `μ ∈ VR^m(S¹; 2π(k−1)/(2k−1))` with `sm_{2k}(μ) ∈ ∂B_{2k}` (`boundaryLaws`) is closed, and
each of its laws has at most `2k + 1` atoms, since the atoms are vertices of an affinely
independent set of `ℝ^{2k}`; so it is compact
(`MetricThickening.isCompact_of_isClosed_of_card_support_le`). The paper obtains the compactness
from the compactness of the space of all probability measures on `S¹`. For `k = 0` the boundary of
`B_0` is empty.

With both properties of `ι`, the arguments of Corollary 21 and Theorem 23
(`nontrivial_groups_of_iota`, `sphereHomotopyType_of_diameterCondition`) give
`nontrivial_groups_circle` and `diameterCondition_imp_sphereHomotopyType`. For
`k = 0` the range `2π(k−1)/(2k−1) ≤ r < 2πk/(2k+1)` of both statements is empty.
-/

noncomputable section

namespace TopComb.CircleThickening

open TopComb TopComb.Rips Real Set Topology CategoryTheory Limits

/-- The boundary of `B_0 ⊆ ℝ⁰` is empty. -/
theorem frontier_orbitope_zero : frontier (orbitope 0) = ∅ := by
  have : Subsingleton (EuclideanSpace ℝ (Fin (2 * 0))) :=
    ⟨fun a b => by ext i; exact absurd i.isLt (by simp)⟩
  rw [Set.Nonempty.eq_univ ⟨0, zero_mem_orbitope 0⟩, frontier_univ]

/-- `2π(k−1)/(2k−1) ≤ r < 2πk/(2k+1)` forces `k ≥ 1`. -/
theorem one_le_of_faceScale_le {k : ℕ} {r : ℝ} (h0 : faceScale k ≤ r)
    (hr : r < 2 * π * k / (2 * k + 1)) : 1 ≤ k := by
  by_contra h
  obtain rfl : k = 0 := by omega
  norm_num [faceScale] at h0 hr
  linarith [pi_pos]

/-- Two laws `μ`, `ν` of `VR^m(S¹; r)` with `sm_{2k}(ν) = sm_{2k}(μ) ∈ ∂B_{2k}` are equal. -/
theorem eq_of_smExt_eq_of_mem_frontier {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    {μ ν : MetricThickening (GeoSphere 1) r} (hμ : smExt k μ ∈ frontier (orbitope k))
    (h : smExt k ν = smExt k μ) : ν = μ :=
  MetricThickening.toFiniteProbability_injective
    ((exists_unique_rep_of_mem_frontier hk hμ).unique h rfl)

/-- Every boundary point `x` of `B_{2k}`, `k ≥ 1`, is `sm_{2k}(μ)` for a law
`μ ∈ VR^m(S¹; 2π(k−1)/(2k−1))`. -/
theorem exists_smExt_eq_of_mem_frontier {k : ℕ} (hk : 1 ≤ k)
    {x : EuclideanSpace ℝ (Fin (2 * k))} (hx : x ∈ frontier (orbitope k)) :
    ∃ μ : MetricThickening (GeoSphere 1) (faceScale k), smExt k μ = x := by
  obtain ⟨μ, hμ, -⟩ := exists_unique_rep_of_mem_frontier hk hx
  exact ⟨⟨μ, fun y hy y' hy' => dist_le_of_mem_support_rep hk hx hμ hy hy'⟩, hμ⟩

/-- `sm_{2k}(ι(x)) = x` for every boundary point `x` of `B_{2k}`, `k ≥ 1`. -/
theorem smExt_iota_of_mem_frontier {k : ℕ} (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin (2 * k))}
    (hx : x ∈ frontier (orbitope k)) : smExt k (iota k x) = x :=
  smExt_iota (exists_smExt_eq_of_mem_frontier hk hx)

/-- `ι(sm_{2k}(μ)) = μ` for every law `μ ∈ VR^m(S¹; 2π(k−1)/(2k−1))` with
`sm_{2k}(μ) ∈ ∂B_{2k}`, `k ≥ 1`. -/
theorem iota_smExt_of_mem_frontier {k : ℕ} (hk : 1 ≤ k)
    {μ : MetricThickening (GeoSphere 1) (faceScale k)} (hμ : smExt k μ ∈ frontier (orbitope k)) :
    iota k (smExt k μ) = μ :=
  iota_eq_of_unique rfl fun _ hν => eq_of_smExt_eq_of_mem_frontier hk hμ hν

/-- A law `μ` with `sm_{2k}(μ) ∈ ∂B_{2k}`, `k ≥ 1`, has at most `2k + 1` atoms. -/
theorem card_support_le_of_mem_frontier {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (μ : MetricThickening (GeoSphere 1) r) (hμ : smExt k μ ∈ frontier (orbitope k)) :
    μ.weights.support.card ≤ 2 * k + 1 := by
  classical
  obtain ⟨V, hind, -, -, hsupp⟩ := exists_face_vertices_of_mem_frontier hk hμ
  have hV : V.card ≤ 2 * k + 1 := by
    have h := (AffineIndependent.card_le_finrank_succ (k := ℝ) hind).trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    rw [finrank_euclideanSpace_fin] at h
    simpa using h
  exact (Finset.card_le_card (hsupp μ.toFiniteProbability rfl)).trans hV

/-- The laws `μ ∈ VR^m(S¹; 2π(k−1)/(2k−1))` with `sm_{2k}(μ) ∈ ∂B_{2k}`; this is the image
`ι(∂B_{2k})`. -/
def boundaryLaws (k : ℕ) : Set (MetricThickening (GeoSphere 1) (faceScale k)) :=
  {μ | smExt k μ ∈ frontier (orbitope k)}

theorem isCompact_boundaryLaws {k : ℕ} (hk : 1 ≤ k) : IsCompact (boundaryLaws k) :=
  MetricThickening.isCompact_of_isClosed_of_card_support_le
    (isClosed_frontier.preimage (continuous_smExt k _)) (2 * k + 1)
    fun μ hμ => card_support_le_of_mem_frontier hk μ hμ

/-- `sm_{2k} : ι(∂B_{2k}) → ∂B_{2k}`, `k ≥ 1`, is a homeomorphism (a continuous bijection from a
compact space to a Hausdorff space). -/
def boundaryLawsHomeomorph {k : ℕ} (hk : 1 ≤ k) : boundaryLaws k ≃ₜ frontier (orbitope k) :=
  haveI := isCompact_iff_compactSpace.1 (isCompact_boundaryLaws hk)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun μ : boundaryLaws k => (⟨smExt k μ.1, μ.2⟩ : frontier (orbitope k)))
      ⟨fun μ ν h => Subtype.ext (eq_of_smExt_eq_of_mem_frontier hk ν.2
          (congrArg Subtype.val h)),
        fun x => by
          obtain ⟨μ, hμ⟩ := exists_smExt_eq_of_mem_frontier hk x.2
          exact ⟨⟨μ, show smExt k μ ∈ frontier (orbitope k) from hμ ▸ x.2⟩, Subtype.ext hμ⟩⟩)
    (((continuous_smExt k _).comp continuous_subtype_val).subtype_mk _)

theorem iota_eq_boundaryLawsHomeomorph_symm {k : ℕ} (hk : 1 ≤ k) (x : frontier (orbitope k)) :
    iota k x = ((boundaryLawsHomeomorph hk).symm x : MetricThickening (GeoSphere 1) _) := by
  set μ := (boundaryLawsHomeomorph hk).symm x
  have h : smExt k μ.1 = x :=
    congrArg Subtype.val ((boundaryLawsHomeomorph hk).apply_symm_apply x)
  rw [← h]
  exact iota_smExt_of_mem_frontier hk μ.2

/-- `ι : ∂B_{2k} → VR^m(S¹; 2π(k−1)/(2k−1))` is continuous. -/
theorem continuousOn_iota (k : ℕ) : ContinuousOn (iota k) (frontier (orbitope k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [frontier_orbitope_zero]
    exact continuousOn_empty _
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (frontier (orbitope k)).domRestrict (iota k) =
      fun x => ((boundaryLawsHomeomorph hk).symm x : MetricThickening (GeoSphere 1) _) :=
    funext (iota_eq_boundaryLawsHomeomorph_symm hk)
  rw [h]
  exact continuous_subtype_val.comp (boundaryLawsHomeomorph hk).symm.continuous

/-- **Lemma 20** of arXiv:1907.06276: for `r ≥ 2π(k−1)/(2k−1)` the map
`ι : ∂B_{2k} → VR^m(S¹; r)` is continuous. -/
theorem continuous_iotaAt (k : ℕ) {r : ℝ} (hr : faceScale k ≤ r) :
    Continuous fun x : frontier (orbitope k) => iotaAt k hr x :=
  (isometry_widenScale hr).continuous.comp
    ((continuousOn_iota k).comp_continuous continuous_subtype_val fun x => x.2)

/-- **Corollary 21** of arXiv:1907.06276: for `2π(k−1)/(2k−1) ≤ r < 2πk/(2k+1)` the groups
`H_{2k−1}(VR^m(S¹; r); ℤ)`, `H^{2k−1}(VR^m(S¹; r); ℤ)` and `π_{2k−1}(VR^m(S¹; r), μ)` (every base
point `μ`) are nontrivial. -/
theorem nontrivial_groups_circle {k : ℕ} {r : ℝ} (h0 : 2 * π * (k - 1) / (2 * k - 1) ≤ r)
    (hr : r < 2 * π * k / (2 * k + 1)) :
    ¬ IsZero (intHomology (2 * k - 1) (MetricThickening (GeoSphere 1) r)) ∧
      ¬ IsZero (intCohomology (2 * k - 1) (MetricThickening (GeoSphere 1) r)) ∧
      ∀ μ : MetricThickening (GeoSphere 1) r,
        Nontrivial (HomotopyGroup (Fin (2 * k - 1)) (MetricThickening (GeoSphere 1) r) μ) := by
  have hk := one_le_of_faceScale_le h0 hr
  exact nontrivial_groups_of_iota hk h0 hr (continuousOn_iota k)
    fun _ hx => smExt_iota_of_mem_frontier hk hx

/-- **Theorem 23** of arXiv:1907.06276: Conjecture 22 for `k` implies Conjecture 6 for `k`. -/
theorem diameterCondition_imp_sphereHomotopyType (k : ℕ)
    (h : DiameterCondition k) : SphereHomotopyType k := fun r hlo hhi => by
  have hk := one_le_of_faceScale_le hlo hhi
  exact sphereHomotopyType_of_diameterCondition hk (continuousOn_iota k)
    (fun _ hx => smExt_iota_of_mem_frontier hk hx) h r hlo hhi

end TopComb.CircleThickening
