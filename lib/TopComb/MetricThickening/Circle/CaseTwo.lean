module

public import TopComb.MetricThickening.Circle.HomotopyType
public import TopComb.MetricThickening.FewAtoms
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

/-!
# The case `k = 2`: Lemma 20, Corollary 21 and Theorem 23

For `k = 2` the scale `2π(k−1)/(2k−1)` is `2π/3` (`faceScale_two`). By Theorem 11 and
Corollary 12, every boundary point `x` of `B_4` is `sm_4(μ)` for exactly one finitely supported
law `μ` on `S¹`, and its support has diameter at most `2π/3`
(`exists_unique_rep_of_mem_frontier_two`, `dist_le_of_mem_support_rep_two`). Hence `ι(x)` is
that law and `sm_4(ι(x)) = x` (`smExt_iota_two`).

**Lemma 20 for `k = 2`** (`continuousOn_iota_two`, `continuous_iotaAt_two`). As in the paper, `ι` is
the inverse of a continuous bijection from a compact space onto the Hausdorff space `∂B_4`: the set
`ι(∂B_4)` of laws `μ ∈ VR^m(S¹; 2π/3)` with `sm_4(μ) ∈ ∂B_4` (`boundaryLawsTwo`) is closed, and each
of its laws has at most five atoms, since the atoms are vertices of an affinely independent set of
`ℝ⁴`; so it is compact (`MetricThickening.isCompact_of_isClosed_of_card_support_le`). The paper
obtains the compactness from the compactness of the space of all probability measures on `S¹`.

With both properties of `ι`, the arguments of Corollary 21 and Theorem 23 give
`nontrivial_groups_circle_below_four_pi_div_five` and
`threeSphereHomotopyType_of_diameterCondition`.
-/

noncomputable section

namespace TopComb.CircleThickening

open TopComb TopComb.Rips Real Set Topology CategoryTheory Limits

theorem faceScale_two : faceScale 2 = 2 * π / 3 := by
  rw [faceScale]
  push_cast
  ring

/-- Two laws `μ`, `ν` of `VR^m(S¹; r)` with `sm_4(ν) = sm_4(μ) ∈ ∂B_4` are equal. -/
theorem eq_of_smExt_eq_of_mem_frontier_two {r : ℝ} {μ ν : MetricThickening (GeoSphere 1) r}
    (hμ : smExt 2 μ ∈ frontier (orbitope 2)) (h : smExt 2 ν = smExt 2 μ) : ν = μ :=
  MetricThickening.toFiniteProbability_injective
    ((exists_unique_rep_of_mem_frontier_two hμ).unique h rfl)

/-- Every boundary point `x` of `B_4` is `sm_4(μ)` for a law `μ ∈ VR^m(S¹; 2π/3)`. -/
theorem exists_smExt_eq_of_mem_frontier_two {x : EuclideanSpace ℝ (Fin (2 * 2))}
    (hx : x ∈ frontier (orbitope 2)) :
    ∃ μ : MetricThickening (GeoSphere 1) (faceScale 2), smExt 2 μ = x := by
  obtain ⟨μ, hμ, -⟩ := exists_unique_rep_of_mem_frontier_two hx
  exact ⟨⟨μ, fun y hy y' hy' => faceScale_two ▸ dist_le_of_mem_support_rep_two hx hμ hy hy'⟩, hμ⟩

/-- `sm_4(ι(x)) = x` for every boundary point `x` of `B_4`. -/
theorem smExt_iota_two {x : EuclideanSpace ℝ (Fin (2 * 2))} (hx : x ∈ frontier (orbitope 2)) :
    smExt 2 (iota 2 x) = x :=
  smExt_iota (exists_smExt_eq_of_mem_frontier_two hx)

/-- `ι(sm_4(μ)) = μ` for every law `μ ∈ VR^m(S¹; 2π/3)` with `sm_4(μ) ∈ ∂B_4`. -/
theorem iota_smExt_two {μ : MetricThickening (GeoSphere 1) (faceScale 2)}
    (hμ : smExt 2 μ ∈ frontier (orbitope 2)) : iota 2 (smExt 2 μ) = μ :=
  iota_eq_of_unique rfl fun _ hν => eq_of_smExt_eq_of_mem_frontier_two hμ hν

/-- A law `μ` with `sm_4(μ) ∈ ∂B_4` has at most five atoms. -/
theorem card_support_le_of_mem_frontier_two {r : ℝ} (μ : MetricThickening (GeoSphere 1) r)
    (hμ : smExt 2 μ ∈ frontier (orbitope 2)) : μ.weights.support.card ≤ 5 := by
  classical
  obtain ⟨V, hind, -, -, hsupp⟩ := exists_face_vertices_of_mem_frontier (by norm_num) hμ
  have hV : V.card ≤ 5 := by
    have h := (AffineIndependent.card_le_finrank_succ (k := ℝ) hind).trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    rw [finrank_euclideanSpace_fin] at h
    simpa using h
  exact (Finset.card_le_card (hsupp μ.toFiniteProbability rfl)).trans hV

/-- The laws `μ ∈ VR^m(S¹; 2π/3)` with `sm_4(μ) ∈ ∂B_4`; this is the image `ι(∂B_4)`. -/
def boundaryLawsTwo : Set (MetricThickening (GeoSphere 1) (faceScale 2)) :=
  {μ | smExt 2 μ ∈ frontier (orbitope 2)}

theorem isCompact_boundaryLawsTwo : IsCompact boundaryLawsTwo :=
  MetricThickening.isCompact_of_isClosed_of_card_support_le
    (isClosed_frontier.preimage (continuous_smExt 2 _)) 5
    fun μ hμ => card_support_le_of_mem_frontier_two μ hμ

/-- `sm_4 : ι(∂B_4) → ∂B_4` is a homeomorphism (a continuous bijection from a compact space to a
Hausdorff space). -/
def boundaryLawsTwoHomeomorph : boundaryLawsTwo ≃ₜ frontier (orbitope 2) :=
  haveI := isCompact_iff_compactSpace.1 isCompact_boundaryLawsTwo
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun μ : boundaryLawsTwo => (⟨smExt 2 μ.1, μ.2⟩ : frontier (orbitope 2)))
      ⟨fun μ ν h => Subtype.ext (eq_of_smExt_eq_of_mem_frontier_two ν.2
          (congrArg Subtype.val h)),
        fun x => by
          obtain ⟨μ, hμ⟩ := exists_smExt_eq_of_mem_frontier_two x.2
          exact ⟨⟨μ, show smExt 2 μ ∈ frontier (orbitope 2) from hμ ▸ x.2⟩, Subtype.ext hμ⟩⟩)
    (((continuous_smExt 2 _).comp continuous_subtype_val).subtype_mk _)

theorem iota_eq_boundaryLawsTwoHomeomorph_symm (x : frontier (orbitope 2)) :
    iota 2 x = (boundaryLawsTwoHomeomorph.symm x : MetricThickening (GeoSphere 1) _) := by
  set μ := boundaryLawsTwoHomeomorph.symm x
  have h : smExt 2 μ.1 = x := congrArg Subtype.val (boundaryLawsTwoHomeomorph.apply_symm_apply x)
  rw [← h]
  exact iota_smExt_two μ.2

/-- `ι : ∂B_4 → VR^m(S¹; 2π/3)` is continuous. -/
theorem continuousOn_iota_two : ContinuousOn (iota 2) (frontier (orbitope 2)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (frontier (orbitope 2)).domRestrict (iota 2) =
      fun x => (boundaryLawsTwoHomeomorph.symm x : MetricThickening (GeoSphere 1) _) :=
    funext iota_eq_boundaryLawsTwoHomeomorph_symm
  rw [h]
  exact continuous_subtype_val.comp boundaryLawsTwoHomeomorph.symm.continuous

/-- **Lemma 20 for `k = 2`** of arXiv:1907.06276: for `r ≥ 2π/3 = 2π(k−1)/(2k−1)` the map
`ι : ∂B_4 → VR^m(S¹; r)` is continuous. -/
theorem continuous_iotaAt_two {r : ℝ} (hr : faceScale 2 ≤ r) :
    Continuous fun x : frontier (orbitope 2) => iotaAt 2 hr x :=
  (isometry_widenScale hr).continuous.comp
    (continuousOn_iota_two.comp_continuous continuous_subtype_val fun x => x.2)

/-- **Corollary 21 for `k = 2`** of arXiv:1907.06276: for `2π/3 ≤ r < 4π/5` the groups
`H₃(VR^m(S¹; r); ℤ)`, `H³(VR^m(S¹; r); ℤ)` and `π₃(VR^m(S¹; r), μ)` (every base point `μ`) are
nontrivial. -/
theorem nontrivial_groups_circle_below_four_pi_div_five {r : ℝ}
    (h0 : 2 * π / 3 ≤ r) (hr : r < 4 * π / 5) :
    ¬ IsZero (intHomology 3 (MetricThickening (GeoSphere 1) r)) ∧
      ¬ IsZero (intCohomology 3 (MetricThickening (GeoSphere 1) r)) ∧
      ∀ μ : MetricThickening (GeoSphere 1) r,
        Nontrivial (HomotopyGroup (Fin 3) (MetricThickening (GeoSphere 1) r) μ) :=
  nontrivial_groups_of_iota (k := 2) (by norm_num) (by rw [faceScale_two]; exact h0)
    (by norm_num; linarith) continuousOn_iota_two fun _ hx => smExt_iota_two hx

/-- **Theorem 23 for `k = 2`** of arXiv:1907.06276: Conjecture 22 for `k = 2` implies
Conjecture 6 for `k = 2`. -/
theorem threeSphereHomotopyType_of_diameterCondition (h : DiameterCondition 2) :
    SphereHomotopyType 2 :=
  sphereHomotopyType_of_diameterCondition (by norm_num) continuousOn_iota_two
    (fun _ hx => smExt_iota_two hx) h

end TopComb.CircleThickening
