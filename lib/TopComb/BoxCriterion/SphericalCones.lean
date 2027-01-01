module

public import TopComb.BoxCriterion.RepresentationSpheres
public import TopComb.HomologicalConnectivity.PointCohomology

/-!
# Unit vectors in a cone

Let `K` be a subset of a Euclidean space that is closed under sums and under multiplication with
nonnegative numbers. If `K` contains a vector `v` and does not contain `-v`, the unit vectors in `K`
form a contractible space: move along the segment to `v` and normalize. The fibres of the
projections in the proof of Theorem 3.6 of arXiv:2610.32086 are of this form.

* `TopComb.BoxCriterion.contractibleSpace_unit_vectors`: the unit vectors in `K`;
* `TopComb.BoxCriterion.isIso_pointCohomologyMap_unit_vectors`: the Čech cohomology.
-/

@[expose] public section

noncomputable section

open Set Metric CategoryTheory Topology TopComb.Cech

namespace TopComb.BoxCriterion

variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (θ : G →* (V ≃ₗᵢ[ℝ] V)) {K : Set V}

/-- **The unit vectors in a cone** `K` form a contractible space if there is a vector `v ∈ K` with
`-v ∉ K`. -/
theorem contractibleSpace_unit_vectors (hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K)
    (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) {v : V} (hv : v ∈ K) (hv' : -v ∉ K) :
    ContractibleSpace {x : RepSphere θ | RepSphere.val θ x ∈ K} := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv' (by rwa [neg_zero])
  let σ : unitInterval × {x : RepSphere θ | RepSphere.val θ x ∈ K} → V :=
    fun q => (1 - (q.1 : ℝ)) • RepSphere.val θ q.2 + (q.1 : ℝ) • v
  have hσ : Continuous σ := by
    have := (RepSphere.continuous_val (θ := θ)).comp
      (continuous_subtype_val (p := (· ∈ {x : RepSphere θ | RepSphere.val θ x ∈ K})))
    fun_prop
  have hσK : ∀ q, σ q ∈ K := fun q => hadd _ (hsmul _ (by linarith [q.1.2.2]) _ q.2.2) _
    (hsmul _ q.1.2.1 _ hv)
  have hσ0 : ∀ q, σ q ≠ 0 := by
    rintro ⟨t, x⟩ h
    rcases eq_or_lt_of_le t.2.1 with ht | ht
    · have h1 : RepSphere.val θ x = 0 := by
        simpa [σ, ← ht] using h
      have h2 := RepSphere.norm_val x.1
      rw [h1, norm_zero] at h2
      exact zero_ne_one h2
    · refine hv' ?_
      have h1 : -v = ((t : ℝ)⁻¹ * (1 - t)) • RepSphere.val θ x := by
        rw [mul_smul, eq_neg_of_add_eq_zero_left h, smul_neg, inv_smul_smul₀ ht.ne']
      rw [h1]
      exact hsmul _ (mul_nonneg (inv_nonneg.2 ht.le) (by linarith [t.2.2])) _ x.2
  have hn : ∀ q, ‖‖σ q‖⁻¹ • σ q‖ = 1 := fun q => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hσ0 q))]
  let F : unitInterval × {x : RepSphere θ | RepSphere.val θ x ∈ K} →
      {x : RepSphere θ | RepSphere.val θ x ∈ K} := fun q =>
    ⟨RepSphere.mk _ (hn q), hsmul _ (inv_nonneg.2 (norm_nonneg _)) _ (hσK q)⟩
  have hF : Continuous F := Continuous.subtype_mk (Continuous.subtype_mk
    ((hσ.norm.inv₀ fun q => norm_ne_zero_iff.2 (hσ0 q)).smul hσ) _) _
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨RepSphere.mk (‖v‖⁻¹ • v) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]),
      hsmul _ (inv_nonneg.2 (norm_nonneg _)) _ hv⟩, ⟨⟨⟨F, hF⟩, fun x => ?_, fun x => ?_⟩⟩⟩
  · refine Subtype.ext (RepSphere.val_injective ?_)
    have h1 : σ (0, x) = RepSphere.val θ x := by simp [σ]
    change ‖σ (0, x)‖⁻¹ • σ (0, x) = RepSphere.val θ x
    rw [h1, RepSphere.norm_val, inv_one, one_smul]
  · refine Subtype.ext (RepSphere.val_injective ?_)
    have h1 : σ (1, x) = v := by simp [σ]
    change ‖σ (1, x)‖⁻¹ • σ (1, x) = ‖v‖⁻¹ • v
    rw [h1]

/-- The unit vectors in a closed cone `K` have the Čech cohomology of a point if there is a vector
`v ∈ K` with `-v ∉ K`. -/
theorem isIso_pointCohomologyMap_unit_vectors [FiniteDimensional ℝ V] {R : Type} [CommRing R]
    (M : ModuleCat.{0} R) (hK : IsClosed K) (hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K)
    (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) {v : V} (hv : v ∈ K) (hv' : -v ∉ K) (n : ℕ) :
    IsIso (pointCohomologyMap ↥{x : RepSphere θ | RepSphere.val θ x ∈ K} M n) := by
  have := contractibleSpace_unit_vectors θ hadd hsmul hv hv'
  have : CompactSpace {x : RepSphere θ | RepSphere.val θ x ∈ K} :=
    isCompact_iff_compactSpace.1 (hK.preimage RepSphere.continuous_val).isCompact
  exact isIso_pointCohomologyMap_of_contractibleSpace M _ n

end TopComb.BoxCriterion
