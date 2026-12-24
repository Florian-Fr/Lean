module

public import TauCeti.Geometry.Manifold.Diffeomorph.Tangent
public import TopComb.EquivariantHomotopy.FamilyHomology.NormalizerComponent
public import TopComb.TransformationGroups.SmoothActions.SliceRepresentation
public import TopComb.TransformationGroups.SmoothBundles.HomogeneousBundle

/-!
# The tangent bundle of a `G`-manifold and of a homogeneous space

* `isSmoothEquivariantVectorBundle_tangent`: the tangent bundle of a `G`-manifold is a
  differentiable `G`-vector bundle, for the action by differentials (T. tom Dieck, *Transformation
  Groups*, p. 67);
* `cosetIsotropyAction I hK`: the representation of the closed subgroup `K` on the tangent space `L`
  of `G/K` at `eK`;
* `tangentCosetDiffeomorph`: the tangent bundle of `G/K` is `G ×_K L`, by an equivariant
  diffeomorphism which is linear on the fibres (Exercise 5 of II.7, p. 155);
* `eq_zero_of_fixed_cosetIsotropy_normalizer`: for `K = N(H)` the space `L` has no vector `≠ 0`
  which is fixed by `H` (Exercise 5 of II.7).
-/

@[expose] public section

noncomputable section

open Bundle Set Topology Function Manifold Module MulAction

open scoped ContDiff Manifold

namespace TopComb

open TwistedProduct

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [IsManifold I ∞ G]
  (M : Type*) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffConstSMul IM ∞ G M] [ContMDiffSMul I IM ∞ G M]

/-- **The tangent bundle of a `G`-manifold is a differentiable `G`-vector bundle** (T. tom Dieck,
*Transformation Groups*, p. 67). The element `g ∈ G` acts by the differential of the translation
`x ↦ g x`. -/
theorem isSmoothEquivariantVectorBundle_tangent :
    IsSmoothEquivariantVectorBundle I IM EM (TangentSpace IM (M := M)) G where
  contMDiffSMul := TangentBundle.instContMDiffSMul
  exists_linearMap g x := ⟨(mfderiv IM IM (fun y : M ↦ g • y) x).toLinearMap, fun _ ↦
    TangentBundle.smul_eq_tangentMap g _⟩

end Tangent

section Coset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G} (hK : IsClosed (K : Set G))

/-- `G` acts on `G/K` by smooth maps. -/
theorem contMDiffConstSMul_coset :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    ContMDiffConstSMul 𝓘(ℝ, Subgroup.QuotientModelSpace I K) ∞ G (G ⧸ K) :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
  haveI := Subgroup.contMDiffSMul_quotientOfIsClosed (I := I) hK
  ⟨fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := I) g⟩

/-- **The tangent bundle of `G/K` is a differentiable `G`-vector bundle.** -/
theorem isSmoothEquivariantVectorBundle_tangent_coset :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) hK
    haveI := contMDiffConstSMul_coset I hK
    IsSmoothEquivariantVectorBundle I 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
      (Subgroup.QuotientModelSpace I K)
      (TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (M := G ⧸ K)) G :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
  haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) hK
  haveI := Subgroup.contMDiffSMul_quotientOfIsClosed (I := I) hK
  haveI := contMDiffConstSMul_coset I hK
  isSmoothEquivariantVectorBundle_tangent I 𝓘(ℝ, Subgroup.QuotientModelSpace I K) G (G ⧸ K)

/-- The point `eK` of `G/K` is fixed by `K`. -/
theorem coe_smul_coset_one {G : Type*} [Group G] {K : Subgroup G} (k : K) :
    (k : G) • ((1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K) :=
  (QuotientGroup.eq.2 (by simp) : ((1 : G) : G ⧸ K) = (((k : G) * 1 : G) : G ⧸ K)).symm

/-- The differential at `eK` of the translation of `G/K` with `k ∈ K`, as an endomorphism of the
tangent space of `G/K` at `eK`, which is the model space of `G/K`. -/
def cosetIsotropyMap (k : K) :
    Subgroup.QuotientModelSpace I K →L[ℝ] Subgroup.QuotientModelSpace I K :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
  mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
    (fun q : G ⧸ K ↦ (k : G) • q) ((1 : G) : G ⧸ K)

/-- The differential of the translation with `k`, on the tangent bundle. -/
theorem mk_cosetIsotropyMap (k : K) (v : Subgroup.QuotientModelSpace I K) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) hK
    haveI := contMDiffConstSMul_coset I hK
    (⟨((1 : G) : G ⧸ K), cosetIsotropyMap I hK k v⟩ :
      TangentBundle 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (G ⧸ K)) =
        (k : G) • ⟨((1 : G) : G ⧸ K), v⟩ := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hK
  have := contMDiffConstSMul_coset I hK
  rw [TangentBundle.smul_eq_tangentMap]
  have key : ∀ (q q' : G ⧸ K) (w : Subgroup.QuotientModelSpace I K), q = q' →
      (⟨q, w⟩ : TangentBundle 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (G ⧸ K)) = ⟨q', w⟩ := by
    rintro q q' w rfl
    rfl
  exact key _ _ _ (coe_smul_coset_one k).symm

/-- **The representation of `K` on the tangent space `L` of `G/K` at `eK`.** The tangent space is
the model space `ℝᵈ`, `d = dim G/K`, and `k ∈ K` acts by the differential of the translation
`q ↦ k q`. -/
@[instance_reducible]
def cosetIsotropyAction : DistribMulAction K (Subgroup.QuotientModelSpace I K) where
  smul k v := cosetIsotropyMap I hK k v
  one_smul v := by
    let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
    have := Subgroup.isManifold_quotientOfIsClosed (I := I) hK
    have := contMDiffConstSMul_coset I hK
    refine TotalSpace.mk_injective (F := Subgroup.QuotientModelSpace I K)
      (E := TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (M := G ⧸ K)) ((1 : G) : G ⧸ K) ?_
    exact (mk_cosetIsotropyMap I hK 1 v).trans (one_smul G _)
  mul_smul k l v := by
    let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
    have := Subgroup.isManifold_quotientOfIsClosed (I := I) hK
    have := contMDiffConstSMul_coset I hK
    refine TotalSpace.mk_injective (F := Subgroup.QuotientModelSpace I K)
      (E := TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (M := G ⧸ K)) ((1 : G) : G ⧸ K) ?_
    refine (mk_cosetIsotropyMap I hK (k * l) v).trans ((mul_smul (k : G) (l : G) _).trans ?_)
    rw [← mk_cosetIsotropyMap I hK l v]
    exact (mk_cosetIsotropyMap I hK k _).symm
  smul_zero k := map_zero (cosetIsotropyMap I hK k)
  smul_add k v w := map_add (cosetIsotropyMap I hK k) v w

/-- The action `cosetIsotropyAction` is given by differentials of translations. -/
theorem cosetIsotropyAction_smul (k : K) (v : Subgroup.QuotientModelSpace I K) :
    letI := cosetIsotropyAction I hK
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    k • v = (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
      (fun q : G ⧸ K ↦ (k : G) • q) ((1 : G) : G ⧸ K) v : Subgroup.QuotientModelSpace I K) :=
  rfl

/-- The representation of `K` on the tangent space of `G/K` is linear over `ℝ`. -/
theorem smulCommClass_cosetIsotropyAction :
    letI := cosetIsotropyAction I hK
    SMulCommClass K ℝ (Subgroup.QuotientModelSpace I K) :=
  letI := cosetIsotropyAction I hK
  ⟨fun k c v ↦ map_smul (cosetIsotropyMap I hK k) c v⟩

/-- The representation of `K` on the tangent space of `G/K` is continuous. -/
theorem continuousSMul_cosetIsotropyAction :
    letI := cosetIsotropyAction I hK
    ContinuousSMul K (Subgroup.QuotientModelSpace I K) := by
  let _ := cosetIsotropyAction I hK
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hK
  have := Subgroup.contMDiffSMul_quotientOfIsClosed (I := I) hK
  have := contMDiffConstSMul_coset I hK
  have hc := (isSmoothEquivariantVectorBundle_tangent_coset I hK).contMDiffSMul
  have : ContinuousSMul G (TangentBundle 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (G ⧸ K)) :=
    ContMDiffSMul.continuousSMul (I := I)
      (I' := 𝓘(ℝ, Subgroup.QuotientModelSpace I K).prod 𝓘(ℝ, Subgroup.QuotientModelSpace I K)) ∞
  constructor
  refine (FiberBundle.totalSpaceMk_isInducing (Subgroup.QuotientModelSpace I K)
    (TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (M := G ⧸ K))
      ((1 : G) : G ⧸ K)).continuous_iff.2 ?_
  have h1 : Continuous fun p : K × Subgroup.QuotientModelSpace I K ↦ (p.1 : G) •
      (⟨((1 : G) : G ⧸ K), p.2⟩ : TangentBundle 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (G ⧸ K)) :=
    (continuous_subtype_val.comp continuous_fst).smul
      ((FiberBundle.totalSpaceMk_isInducing (Subgroup.QuotientModelSpace I K)
        (TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (M := G ⧸ K))
          ((1 : G) : G ⧸ K)).continuous.comp continuous_snd)
  exact h1.congr fun p ↦ (mk_cosetIsotropyMap I hK p.1 p.2).symm

/-- The representation of `K` on the tangent space of `G/K` is a smooth action. -/
theorem isSmoothSubgroupAction_cosetIsotropyAction [T2Space G] :
    letI := cosetIsotropyAction I hK
    IsSmoothSubgroupAction I 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
      (Subgroup.QuotientModelSpace I K) hK :=
  letI := cosetIsotropyAction I hK
  haveI := smulCommClass_cosetIsotropyAction I hK
  haveI := continuousSMul_cosetIsotropyAction I hK
  isSmoothSubgroupAction_linear I hK _

/-- The map `G → G/K`, `g ↦ g eK`, is a submersion. -/
theorem isSubmersion_smul_coset_one :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    IsSubmersion I 𝓘(ℝ, Subgroup.QuotientModelSpace I K) ∞
      fun g : G ↦ g • ((1 : G) : G ⧸ K) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have h : (fun g : G ↦ g • ((1 : G) : G ⧸ K)) = QuotientGroup.mk :=
    funext fun g ↦ congrArg QuotientGroup.mk (mul_one g)
  rw [h]
  exact Subgroup.isSubmersion_quotientMk hK

/-- An element of `G` which fixes `eK` belongs to `K`. -/
theorem mem_of_smul_coset_one_eq {G : Type*} [Group G] {K : Subgroup G} {g : G}
    (h : g • ((1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K)) : g ∈ K := by
  have h1 := QuotientGroup.eq.1 (h : ((g * 1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K))
  simpa using h1

/-- `G` is transitive on `G/K`. -/
theorem exists_smul_coset_one_eq {G : Type*} [Group G] {K : Subgroup G} (q : G ⧸ K) :
    ∃ g : G, g • ((1 : G) : G ⧸ K) = q := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨g, congrArg QuotientGroup.mk (mul_one g)⟩

/-- **The tangent bundle of `G/K` is `G ×_K L`** (T. tom Dieck, *Transformation Groups*, Exercise 5
of II.7, p. 155). Let `K` be a closed subgroup of the compact Lie group `G` and let `L` be the
tangent space of `G/K` at `eK` with the action of `K` by differentials. The diffeomorphism
`G ×_K L ≅ T(G/K)` sends `[g, v]` to the image of `v` under the differential of the translation by
`g`. -/
def tangentCosetDiffeomorph [T2Space G] [CompactSpace G] :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) hK
    letI := cosetIsotropyAction I hK
    letI := smoothChartedSpace I (isSmoothSubgroupAction_cosetIsotropyAction I hK)
    TwistedProduct K (Subgroup.QuotientModelSpace I K)
      ≃ₘ^∞⟮𝓘(ℝ, SmoothModelSpace I K (Subgroup.QuotientModelSpace I K)),
        𝓘(ℝ, Subgroup.QuotientModelSpace I K).tangent⟯
      TangentBundle 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (G ⧸ K) :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
  haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) hK
  haveI := contMDiffConstSMul_coset I hK
  letI := cosetIsotropyAction I hK
  fibreExtensionDiffeomorph (E := TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (M := G ⧸ K))
    (LinearEquiv.refl ℝ _) (mk_cosetIsotropyMap I hK)
    (isSmoothSubgroupAction_cosetIsotropyAction I hK)
    (isSmoothEquivariantVectorBundle_tangent_coset I hK) (fun _ ↦ mem_of_smul_coset_one_eq)
    exists_smul_coset_one_eq (isSubmersion_smul_coset_one I hK)

/-- The diffeomorphism `tangentCosetDiffeomorph` on classes. -/
theorem tangentCosetDiffeomorph_mk [T2Space G] [CompactSpace G] (g : G)
    (v : Subgroup.QuotientModelSpace I K) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) hK
    haveI := contMDiffConstSMul_coset I hK
    letI := cosetIsotropyAction I hK
    letI := smoothChartedSpace I (isSmoothSubgroupAction_cosetIsotropyAction I hK)
    tangentCosetDiffeomorph I hK (TwistedProduct.mk g v) =
      g • (⟨((1 : G) : G ⧸ K), v⟩ :
        TangentBundle 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (G ⧸ K)) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hK
  have := contMDiffConstSMul_coset I hK
  let _ := cosetIsotropyAction I hK
  exact fibreExtension_mk
    (E := TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (M := G ⧸ K))
    (V := Subgroup.QuotientModelSpace I K) (b := ((1 : G) : G ⧸ K))
    (LinearEquiv.refl ℝ (Subgroup.QuotientModelSpace I K)) (mk_cosetIsotropyMap I hK) g v

/-- The diffeomorphism `tangentCosetDiffeomorph` is equivariant. -/
theorem tangentCosetDiffeomorph_smul [T2Space G] [CompactSpace G] (g : G) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) hK
    haveI := contMDiffConstSMul_coset I hK
    letI := cosetIsotropyAction I hK
    letI := smoothChartedSpace I (isSmoothSubgroupAction_cosetIsotropyAction I hK)
    ∀ z : TwistedProduct K (Subgroup.QuotientModelSpace I K),
      tangentCosetDiffeomorph I hK (g • z) = g • tangentCosetDiffeomorph I hK z := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hK
  have := contMDiffConstSMul_coset I hK
  let _ := cosetIsotropyAction I hK
  exact fibreExtension_smul
    (E := TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (M := G ⧸ K))
    (V := Subgroup.QuotientModelSpace I K) (b := ((1 : G) : G ⧸ K))
    (LinearEquiv.refl ℝ (Subgroup.QuotientModelSpace I K)) (mk_cosetIsotropyMap I hK) g

/-- The diffeomorphism `tangentCosetDiffeomorph` covers the identity of `G/K`. -/
theorem proj_tangentCosetDiffeomorph [T2Space G] [CompactSpace G] :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) hK
    letI := cosetIsotropyAction I hK
    letI := smoothChartedSpace I (isSmoothSubgroupAction_cosetIsotropyAction I hK)
    ∀ z : TwistedProduct K (Subgroup.QuotientModelSpace I K),
      (tangentCosetDiffeomorph I hK z).proj = twistedProj z := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hK
  have := contMDiffConstSMul_coset I hK
  let _ := cosetIsotropyAction I hK
  let _ := smoothChartedSpace I (isSmoothSubgroupAction_cosetIsotropyAction I hK)
  intro z
  obtain ⟨g, v, rfl⟩ := mk_surjective z
  rw [tangentCosetDiffeomorph_mk, twistedProj_mk]
  refine ((isSmoothEquivariantVectorBundle_tangent_coset I hK).proj_smul g _).trans ?_
  exact congrArg QuotientGroup.mk (mul_one g)

/-- **`L^H = {0}`** (T. tom Dieck, *Transformation Groups*, Exercise 5 of II.7, p. 155). Let `N` be
the normalizer of the closed subgroup `H` of the compact Lie group `G`. In the tangent space `L` of
`G/N` at `eN` only the zero vector is fixed by `H`, because `eN` is an isolated point of `(G/N)^H`.
-/
theorem eq_zero_of_fixed_cosetIsotropy_normalizer [T2Space G] [CompactSpace G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (hN : IsClosed (Subgroup.normalizer (H : Set G) : Set G))
    (v : Subgroup.QuotientModelSpace I (Subgroup.normalizer (H : Set G)))
    (hv : ∀ n : Subgroup.normalizer (H : Set G), (n : G) ∈ H →
      letI := cosetIsotropyAction I hN
      n • v = v) : v = 0 := by
  let _ := subgroupChartedSpace I hH
  have := lieGroup_subgroupChartedSpace I hH
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hN
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hN
  have hs : ContMDiffSMul 𝓘(ℝ, SubgroupModelSpace I H)
      𝓘(ℝ, Subgroup.QuotientModelSpace I (Subgroup.normalizer (H : Set G))) ∞ H
        (G ⧸ Subgroup.normalizer (H : Set G)) :=
    haveI := Subgroup.contMDiffSMul_quotientOfIsClosed (I := I) hN
    isSmoothSubgroupAction_restrict I hH
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have : SecondCountableTopology HG := I.secondCountableTopology
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact HG G
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  set x : G ⧸ Subgroup.normalizer (H : Set G) := ((1 : G) : G ⧸ Subgroup.normalizer (H : Set G))
  -- A linear coordinate system of `G/N` at `eN`, equivariant for `H`.
  obtain ⟨m, ρ, ψ, hρ, hψ, hinj, h0, heq⟩ := exists_linearization 𝓘(ℝ, SubgroupModelSpace I H)
    𝓘(ℝ, Subgroup.QuotientModelSpace I (Subgroup.normalizer (H : Set G))) (G := H) (x := x)
    normalizer_coset_mem_fixedPoints
  -- The vector `w` with `dψ(w) = v` is fixed by `H`.
  set J := 𝓘(ℝ, Subgroup.QuotientModelSpace I (Subgroup.normalizer (H : Set G)))
  let D : EuclideanSpace ℝ (Fin m) ≃L[ℝ]
      Subgroup.QuotientModelSpace I (Subgroup.normalizer (H : Set G)) :=
    (hψ 0).mfderivToContinuousLinearEquiv (by simp)
  have hD (u : EuclideanSpace ℝ (Fin m)) : D u = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) J ψ 0 u :=
    rfl
  have hψd (u : EuclideanSpace ℝ (Fin m)) :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) J ψ u :=
    (hψ u).mdifferentiableAt (by simp)
  have hw (h : H) : orthogonalOp ρ h (D.symm v) = D.symm v := by
    refine D.injective ?_
    rw [D.apply_symm_apply]
    have h1 : ψ ∘ orthogonalOp ρ h = (fun q ↦ h • q) ∘ ψ := funext (heq h)
    have h2 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) J (ψ ∘ orthogonalOp ρ h) 0 (D.symm v) :
        Subgroup.QuotientModelSpace I (Subgroup.normalizer (H : Set G))) =
          D (orthogonalOp ρ h (D.symm v)) := by
      have h3 := mfderiv_comp_apply (0 : EuclideanSpace ℝ (Fin m)) (hψd (orthogonalOp ρ h 0))
        (orthogonalOp ρ h).mdifferentiableAt (D.symm v)
      rw [ContinuousLinearMap.mfderiv_eq] at h3
      refine h3.trans ?_
      rw [hD]
      exact congrArg (fun y ↦ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) J ψ y
        (orthogonalOp ρ h (D.symm v)) :
          Subgroup.QuotientModelSpace I (Subgroup.normalizer (H : Set G))))
        (map_zero (orthogonalOp ρ h))
    have hdiff (q : G ⧸ Subgroup.normalizer (H : Set G)) :
        MDifferentiableAt J J (fun q : G ⧸ Subgroup.normalizer (H : Set G) ↦ h • q) q :=
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, SubgroupModelSpace I H)) (I' := J) (n := ∞)
        h).mdifferentiable (by simp) q
    have h4 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) J ((fun q ↦ h • q) ∘ ψ) 0 (D.symm v) :
        Subgroup.QuotientModelSpace I (Subgroup.normalizer (H : Set G))) =
          mfderiv J J (fun q : G ⧸ Subgroup.normalizer (H : Set G) ↦ h • q) (ψ 0) v := by
      refine (mfderiv_comp_apply (0 : EuclideanSpace ℝ (Fin m)) (hdiff _) (hψd 0) _).trans ?_
      exact congrArg _ (D.apply_symm_apply v)
    rw [← h2, h1, h4]
    refine Eq.trans ?_ (hv ⟨h, Subgroup.le_normalizer h.2⟩ h.2)
    exact congrArg (fun q ↦ (mfderiv J J (fun q : G ⧸ Subgroup.normalizer (H : Set G) ↦
      h • q) q v : Subgroup.QuotientModelSpace I (Subgroup.normalizer (H : Set G)))) h0
  let _ := orthogonalDistribMulAction ρ
  have hw0 : D.symm v = 0 := eq_zero_of_fixed_of_chart hG hH
    (fun h t u ↦ map_smul (orthogonalOp ρ h) t u) h0 (hψd 0).continuousAt Filter.univ_mem
    (hinj.injOn) (fun h u _ ↦ heq h u) hw
  exact D.symm.map_eq_zero_iff.1 hw0

end Coset

end TopComb
