module

public import TopComb.TransformationGroups.OrthogonalAction
public import TopComb.TransformationGroups.SmoothNormalBundles.StratumStructureGroup
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# The group `N(H)/H` for a sphere `G/H`

Let a compact group `G` act orthogonally on a Euclidean space `V` and let `G/H` be equivariantly
homeomorphic to the unit sphere of `V`. Then `N(H)/H`, the fixed set of `H` in `G/H`, is
homeomorphic to the unit sphere of the subspace of the vectors of `V` fixed by `H`. So `N(H)/H` is
connected or has two elements. This is used for Theorem V.2.1(d) of G. E. Bredon, *Introduction to
Compact Transformation Groups* (Academic Press, 1972), p. 230.

## Main results

* `TopComb.exists_normalizerQuotientToCoset_eq_of_smul_eq`: the cosets fixed by `H` come from the
  normalizer.
* `TopComb.subgroupFixedVectors`: the subspace of the vectors fixed by `H`.
* `TopComb.connectedSpace_normalizerQuotient_or`: `N(H)/H` is connected or has two elements.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Module Metric

namespace TopComb

variable {G : Type*} [Group G] {H : Subgroup G}

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- A coset `g H` that is fixed by `H` is the coset of an element of the normalizer. -/
theorem exists_normalizerQuotientToCoset_eq_of_smul_eq (hH : IsClosed (H : Set G)) {q : G ⧸ H}
    (hq : ∀ h ∈ H, h • q = q) : ∃ k : NormalizerQuotient H, normalizerQuotientToCoset k = q := by
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
  have hN : c⁻¹ ∈ Subgroup.normalizer (H : Set G) := by
    refine (mem_normalizer_iff_forall_conj_mem hH).2 fun h hh ↦ ?_
    have h1 := hq h hh
    rw [MulAction.Quotient.smul_coe, eq_comm, QuotientGroup.eq, smul_eq_mul, ← mul_assoc] at h1
    rwa [inv_inv]
  exact ⟨((⟨c, (Subgroup.inv_mem_iff _).1 hN⟩ : Subgroup.normalizer (H : Set G)) :
    NormalizerQuotient H), normalizerQuotientToCoset_mk _⟩

variable {n : ℕ}

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- **The vectors fixed by `H`** in an orthogonal representation of `G`. -/
def subgroupFixedVectors (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (H : Subgroup G) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {v | ∀ h ∈ H, orthogonalOp ρ h v = v}
  add_mem' hv hw h hh := by rw [map_add, hv h hh, hw h hh]
  zero_mem' _ _ := map_zero _
  smul_mem' c v hv h hh := by rw [map_smul, hv h hh]

variable {ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ}
  {e : G ⧸ H ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1}

/-- The fixed set of `H` in `G/H` is the unit sphere of the vectors fixed by `H`. -/
theorem range_normalizerQuotient (hH : IsClosed (H : Set G)) (he : ∀ (g : G) (q : G ⧸ H),
      (e (g • q) : EuclideanSpace ℝ (Fin n)) = orthogonalOp ρ g (e q)) :
    range (fun k : NormalizerQuotient H =>
      (e (normalizerQuotientToCoset k) : EuclideanSpace ℝ (Fin n))) =
      (subgroupFixedVectors ρ H).subtype '' sphere (0 : subgroupFixedVectors ρ H) 1 := by
  ext v
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨⟨e (normalizerQuotientToCoset k), fun h hh => ?_⟩, ?_, rfl⟩
    · rw [← he, smul_normalizerQuotientToCoset k hh]
    · exact mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 (e _).2)
  · rintro ⟨v, hv, rfl⟩
    have hv' : (v : EuclideanSpace ℝ (Fin n)) ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hv)
    obtain ⟨k, hk⟩ := exists_normalizerQuotientToCoset_eq_of_smul_eq hH (q := e.symm ⟨v, hv'⟩)
      fun h hh => e.injective <| Subtype.ext <| by
        rw [he, e.apply_symm_apply]
        exact v.2 h hh
    refine ⟨k, ?_⟩
    change (e (normalizerQuotientToCoset k) : EuclideanSpace ℝ (Fin n)) = v
    rw [hk, e.apply_symm_apply]

/-- **The group `N(H)/H` of a sphere `G/H` is connected or has two elements.** Let `G/H` be
equivariantly homeomorphic to the unit sphere of an orthogonal representation of the compact group
`G`. Then `N(H)/H` is connected or consists of `1` and one other element. -/
theorem connectedSpace_normalizerQuotient_or (hH : IsClosed (H : Set G))
    (he : ∀ (g : G) (q : G ⧸ H),
      (e (g • q) : EuclideanSpace ℝ (Fin n)) = orthogonalOp ρ g (e q)) :
    ConnectedSpace (NormalizerQuotient H) ∨
      ∃ δ : NormalizerQuotient H, δ ≠ 1 ∧ ∀ k, k = 1 ∨ k = δ := by
  let j : NormalizerQuotient H → EuclideanSpace ℝ (Fin n) := fun k =>
    e (normalizerQuotientToCoset k)
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp
    (e.isEmbedding.comp (isClosedEmbedding_normalizerQuotientToCoset hH).isEmbedding)
  have hr : range j =
      (subgroupFixedVectors ρ H).subtype '' sphere (0 : subgroupFixedVectors ρ H) 1 :=
    range_normalizerQuotient hH he
  obtain ⟨v₀, hv₀, hjv₀⟩ : j 1 ∈
      (subgroupFixedVectors ρ H).subtype '' sphere (0 : subgroupFixedVectors ρ H) 1 :=
    hr ▸ mem_range_self 1
  have hne : v₀ ≠ 0 := ne_zero_of_mem_unit_sphere ⟨v₀, hv₀⟩
  have hpos : 0 < finrank ℝ (subgroupFixedVectors ρ H) := finrank_pos_iff_exists_ne_zero.2 ⟨v₀, hne⟩
  rcases (Nat.one_le_iff_ne_zero.2 hpos.ne').eq_or_lt
    with h1 | h1
  · right
    obtain ⟨δ, hδ⟩ : -(v₀ : EuclideanSpace ℝ (Fin n)) ∈ range j := by
      rw [hr]
      exact ⟨-v₀, mem_sphere_zero_iff_norm.2 ((norm_neg _).trans
        (mem_sphere_zero_iff_norm.1 hv₀)), rfl⟩
    refine ⟨δ, fun h => ?_, fun k => ?_⟩
    · rw [h, ← hjv₀] at hδ
      have h2 : (2 : ℝ) • (v₀ : EuclideanSpace ℝ (Fin n)) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [show (v₀ : EuclideanSpace ℝ (Fin n)) = -v₀ from hδ]
        exact neg_add_cancel _
      exact hne (Subtype.ext ((smul_eq_zero.1 h2).resolve_left two_ne_zero))
    · obtain ⟨v, hv, hjv⟩ : j k ∈
          (subgroupFixedVectors ρ H).subtype '' sphere (0 : subgroupFixedVectors ρ H) 1 :=
        hr ▸ mem_range_self k
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one h1.symm hne v
      have hc : |c| = 1 := by
        have := mem_sphere_zero_iff_norm.1 hv
        rwa [norm_smul, mem_sphere_zero_iff_norm.1 hv₀, mul_one, Real.norm_eq_abs] at this
      rcases eq_or_eq_neg_of_abs_eq hc with rfl | rfl
      · refine .inl (hj.injective ?_)
        rw [← hjv, ← hjv₀, one_smul]
      · refine .inr (hj.injective ?_)
        rw [← hjv, hδ, neg_smul, one_smul]
        rfl
  · left
    have hc : IsConnected (range j) := by
      rw [hr]
      refine (isConnected_sphere ?_ 0 zero_le_one).image _ (continuous_subtype_val.continuousOn)
      rw [← finrank_eq_rank]
      exact_mod_cast h1
    have := isConnected_iff_connectedSpace.1 hc
    exact hj.toHomeomorph.symm.surjective.connectedSpace hj.toHomeomorph.symm.continuous

end TopComb
