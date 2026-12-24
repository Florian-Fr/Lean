module

public import TopComb.EquivariantHomotopy.WirthmullerLie.OrbitDifferential
public import TopComb.TransformationGroups.SmoothBundles.TangentBundle
public import TopComb.CompactLie.WeylMorse

/-!
# The tangent representation of a homogeneous space and the Lie algebra

Let `H` be a closed subgroup of a compact Lie group `G`. The group `H` acts on the tangent space
`T(G/H)` at `eH` by the differentials of the translations (`TopComb.cosetIsotropyAction`).

* `TopComb.cosetDifferential`: the differential `𝔤 → T(G/H)` of the projection `G → G/H`. It is
  surjective, equivariant with respect to the adjoint action of `H`, and its kernel is the Lie
  algebra `𝔥` of `H`.
* `TopComb.IsTangentLift`: the equivariant linear maps `ι : L → 𝔤` which lift an equivariant linear
  map `θ : L → T(G/H)`.
* `TopComb.exists_isTangentLift`: an equivariant isomorphism `θ : L ≅ T(G/H)` has such a lift, since
  `𝔥` has an `H`-invariant complement in `𝔤`; and the image of each lift is a complement of `𝔥`
  (`TopComb.IsTangentLift.isCompl`).
-/

@[expose] public section

noncomputable section

open Set Topology Filter Function Manifold Module TauCeti TauCeti.Lie

open scoped ContDiff Manifold

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G] [T2Space G]
  {H : Subgroup G} (hH : IsClosed (H : Set G))

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **The differential `𝔤 → T(G/H)` of the projection** `G → G/H` at the unit element, given as the
differential of `X ↦ exp(X) H` at `0`. -/
def cosetDifferential : LeftInvariantDerivation I G →ₗ[ℝ] Subgroup.QuotientModelSpace I H :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  (mfderiv 𝓘(ℝ, LeftInvariantDerivation I G) 𝓘(ℝ, Subgroup.QuotientModelSpace I H)
    (cosetExp (I := I) H 1) 0 :
      LeftInvariantDerivation I G →L[ℝ] Subgroup.QuotientModelSpace I H).toLinearMap

theorem surjective_cosetDifferential : Surjective (cosetDifferential I hH) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  exact isRegularPoint_iff.1 (isRegularPoint_cosetExp hH 1)

/-- The kernel of the differential of the projection `G → G/H` is the Lie algebra of `H`. -/
theorem cosetDifferential_eq_zero_iff (X : LeftInvariantDerivation I G) :
    cosetDifferential I hH X = 0 ↔ X ∈ lieSubalgebraOfSubgroup (I := I) H := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have h1 : (lieSubalgebraOfSubgroup (I := I) H).toSubmodule ≤
      LinearMap.ker (cosetDifferential I hH) := fun W hW ↦
    mfderiv_cosetExp_apply_eq_zero hH 1 hW
  have h2 := LinearMap.finrank_range_add_finrank_ker (cosetDifferential I hH)
  rw [LinearMap.range_eq_top.2 (surjective_cosetDifferential I hH), finrank_top,
    (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I)
      (G := G)).toLinearEquiv.finrank_eq] at h2
  have h3 := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup I H hH
  have h4 := Submodule.eq_of_le_of_finrank_eq h1 (by omega)
  change X ∈ LinearMap.ker (cosetDifferential I hH) ↔ _
  rw [← h4]
  rfl

/-- **The differential of the projection `G → G/H` is equivariant**: `H` acts on `𝔤` by the adjoint
action and on the tangent space of `G/H` by the differentials of the translations. -/
theorem cosetDifferential_Ad (h : H) (X : LeftInvariantDerivation I G) :
    letI := cosetIsotropyAction I hH
    cosetDifferential I hH (Ad (I := I) (h : G) X) = h • cosetDifferential I hH X := by
  let _ := cosetIsotropyAction I hH
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have := contMDiffConstSMul_coset I hH
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let A : LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G :=
    LinearMap.toContinuousLinearMap (Ad (I := I) (h : G)).toLinearEquiv.toLinearMap
  have hA : ∀ Y, A Y = Ad (I := I) (h : G) Y := fun _ ↦ rfl
  let c := cosetExp (I := I) (G := G) H 1
  have hc : ∀ Y, MDifferentiableAt 𝓘(ℝ, LeftInvariantDerivation I G)
      𝓘(ℝ, Subgroup.QuotientModelSpace I H) c Y := fun Y ↦
    (contMDiff_cosetExp hH 1).mdifferentiableAt (by simp)
  have hcA : c ∘ A = (fun q : G ⧸ H ↦ (h : G) • q) ∘ c := by
    funext Y
    change ((1 * lieExp (I := I) (Ad (I := I) (h : G) Y) : G) : G ⧸ H) =
      ((h * (1 * lieExp (I := I) Y) : G) : G ⧸ H)
    rw [one_mul, one_mul, ← conj_lieExp]
    exact QuotientGroup.mk_mul_of_mem _ (H.inv_mem h.2)
  have h0 : c 0 = ((1 : G) : G ⧸ H) := cosetExp_zero H 1
  have hs : MDifferentiableAt 𝓘(ℝ, Subgroup.QuotientModelSpace I H)
      𝓘(ℝ, Subgroup.QuotientModelSpace I H) (fun q : G ⧸ H ↦ (h : G) • q) (c 0) :=
    (ContMDiffConstSMul.contMDiff_const_smul (n := ∞) (h : G)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (0 : LeftInvariantDerivation I G) (hc (A 0)) A.mdifferentiableAt
  have h2 := mfderiv_comp (0 : LeftInvariantDerivation I G) hs (hc 0)
  rw [hcA] at h1
  have h3 := congrArg (fun D ↦ D X) (h1.symm.trans h2)
  have h4 : ∀ q, q = ((1 : G) : G ⧸ H) → ∀ w : Subgroup.QuotientModelSpace I H,
      (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I H) 𝓘(ℝ, Subgroup.QuotientModelSpace I H)
        (fun q : G ⧸ H ↦ (h : G) • q) q : _ →L[ℝ] Subgroup.QuotientModelSpace I H) w = h • w := by
    rintro q rfl w
    rfl
  have h5 : ∀ Z, Z = 0 → ∀ Y,
      (mfderiv 𝓘(ℝ, LeftInvariantDerivation I G) 𝓘(ℝ, Subgroup.QuotientModelSpace I H) c Z :
        LeftInvariantDerivation I G →L[ℝ] Subgroup.QuotientModelSpace I H) Y =
          cosetDifferential I hH Y := by
    rintro Z rfl Y
    rfl
  have h6 : (mfderiv 𝓘(ℝ, LeftInvariantDerivation I G) 𝓘(ℝ, LeftInvariantDerivation I G) A 0 :
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G) X = A X := by
    rw [mfderiv_eq_fderiv, A.fderiv]
    rfl
  exact ((h5 (A 0) (map_zero A) _).symm.trans (congrArg _ h6.symm)).trans
    (h3.trans (h4 _ h0 _))

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [DistribMulAction H L]

/-- The condition that `ι : L → 𝔤` is an equivariant lift of the linear map `θ : L → T(G/H)`. -/
structure IsTangentLift (θ : L →ₗ[ℝ] Subgroup.QuotientModelSpace I H)
    (ι : L →ₗ[ℝ] LeftInvariantDerivation I G) : Prop where
  cosetDifferential_apply : ∀ l, cosetDifferential I hH (ι l) = θ l
  map_smul : ∀ (h : H) l, ι (h • l) = Ad (I := I) (h : G) (ι l)

variable {I hH}

omit [DistribMulAction H L] in
theorem isCompl_of_cosetDifferential {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H}
    {ι : L →ₗ[ℝ] LeftInvariantDerivation I G} (h : ∀ l, cosetDifferential I hH (ι l) = θ l) :
    Injective ι ∧
      IsCompl (LinearMap.range ι) (lieSubalgebraOfSubgroup (I := I) H).toSubmodule := by
  refine ⟨fun l l' e ↦ θ.injective (by rw [← h, ← h, e]), isCompl_iff.2 ⟨?_, ?_⟩⟩
  · rw [Submodule.disjoint_def]
    rintro _ ⟨l, rfl⟩ hl
    have h1 := (cosetDifferential_eq_zero_iff I hH (ι l)).2 hl
    rw [h, θ.map_eq_zero_iff] at h1
    rw [h1, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    refine Submodule.mem_sup.2 ⟨ι (θ.symm (cosetDifferential I hH X)), ⟨_, rfl⟩,
      X - ι (θ.symm (cosetDifferential I hH X)), ?_, add_sub_cancel _ _⟩
    refine (cosetDifferential_eq_zero_iff I hH _).1 ?_
    rw [map_sub, h, θ.apply_symm_apply, sub_self]

/-- A lift of an isomorphism is injective, and its image is a complement of the Lie algebra of `H`.
-/
theorem IsTangentLift.isCompl {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H}
    {ι : L →ₗ[ℝ] LeftInvariantDerivation I G} (h : IsTangentLift I hH θ.toLinearMap ι) :
    Injective ι ∧ IsCompl (LinearMap.range ι) (lieSubalgebraOfSubgroup (I := I) H).toSubmodule :=
  isCompl_of_cosetDifferential h.cosetDifferential_apply

/-- **Existence of lifts.** An equivariant isomorphism of `L` to the tangent representation of
`G/H` lifts to an equivariant linear map to the Lie algebra of `G`. -/
theorem exists_isTangentLift [CompactSpace G] (θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H)
    (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l) :
    ∃ ι : L →ₗ[ℝ] LeftInvariantDerivation I G, IsTangentLift I hH θ.toLinearMap ι := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  let _ : DistribMulAction H (LeftInvariantDerivation I G) :=
    { smul := fun h X ↦ Ad (I := I) (h : G) X
      one_smul := fun X ↦ by
        change Ad (I := I) (1 : G) X = X
        rw [Ad_one]
        rfl
      mul_smul := fun h h' X ↦ by
        change Ad (I := I) ((h : G) * h') X = _
        rw [Ad_mul]
        rfl
      smul_zero := fun h ↦ map_zero (Ad (I := I) (h : G))
      smul_add := fun h ↦ map_add (Ad (I := I) (h : G)) }
  have hAd : ∀ (h : H) (X : LeftInvariantDerivation I G), h • X = Ad (I := I) (h : G) X :=
    fun _ _ ↦ rfl
  have : SMulCommClass H ℝ (LeftInvariantDerivation I G) :=
    ⟨fun h c X ↦ map_smul (Ad (I := I) (h : G)) c X⟩
  have : ContinuousSMul H (LeftInvariantDerivation I G) :=
    ⟨(contMDiff_Ad_apply (I := I) (G := G)).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨Q, hQ, hQH⟩ := exists_isCompl_of_compactSpace (K := H)
    (lieSubalgebraOfSubgroup (I := I) H).toSubmodule fun h X hX ↦
      Ad_mem_lieSubalgebraOfSubgroup (Subgroup.le_normalizer h.2) hX
  let D : Q →ₗ[ℝ] Subgroup.QuotientModelSpace I H := (cosetDifferential I hH).domRestrict Q
  have hD : Bijective D := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro X hX
      exact Subtype.ext (Submodule.disjoint_def.1 hQ.disjoint (X : LeftInvariantDerivation I G)
        ((cosetDifferential_eq_zero_iff I hH _).1 hX) X.2)
    · intro x
      obtain ⟨X, rfl⟩ := surjective_cosetDifferential I hH x
      have hX : X ∈ (lieSubalgebraOfSubgroup (I := I) H).toSubmodule ⊔ Q := by
        rw [hQ.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨Y, hY, Z, hZ, rfl⟩ := Submodule.mem_sup.1 hX
      refine ⟨⟨Z, hZ⟩, ?_⟩
      change cosetDifferential I hH Z = _
      rw [map_add, (cosetDifferential_eq_zero_iff I hH Y).2 hY, zero_add]
  let δ := LinearEquiv.ofBijective D hD
  have hδ : ∀ x, cosetDifferential I hH (δ.symm x : LeftInvariantDerivation I G) = x :=
    fun x ↦ δ.apply_symm_apply x
  refine ⟨Q.subtype ∘ₗ δ.symm.toLinearMap ∘ₗ θ.toLinearMap, fun l ↦ hδ _, fun h l ↦ ?_⟩
  have h1 : δ.symm (θ (h • l)) = ⟨h • (δ.symm (θ l) : LeftInvariantDerivation I G),
      hQH h _ (δ.symm (θ l)).2⟩ := by
    refine hD.1 ((δ.apply_symm_apply _).trans ?_)
    change _ = cosetDifferential I hH (Ad (I := I) (h : G) (δ.symm (θ l)))
    rw [cosetDifferential_Ad, hδ, hθ]
  exact congrArg Subtype.val h1

end TopComb
