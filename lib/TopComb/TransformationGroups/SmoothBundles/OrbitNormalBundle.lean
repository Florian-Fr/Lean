module

public import TopComb.TransformationGroups.SmoothActions.SliceRepresentation
public import TopComb.TransformationGroups.SmoothBundles.EmbeddingNormalBundle
public import TopComb.TransformationGroups.SmoothBundles.TangentBundle

/-!
# The smooth normal bundle of an orbit

Let the compact Lie group `G` act smoothly on the manifold `M` and let `x ∈ M`. The orbit of `x` is
the image of the equivariant smooth embedding `G/G_x → M`, `g G_x ↦ g x`. Its normal bundle is a
differentiable `G`-vector bundle over `G/G_x`, and it is diffeomorphic to `G ×_{G_x} S_x`, where
`S_x = T_x M / T_x(Gx)` is the slice representation (T. tom Dieck, *Transformation Groups*, p. 70).

* `orbitEmbedding I IM x`: the embedding `G/G_x → M` as a bundled smooth embedding;
* `isSmoothEquivariantVectorBundle_orbitNormal`: its normal bundle is a differentiable `G`-vector
  bundle;
* `orbitNormalSpaceEquiv I IM x`: the fibre over `e G_x` is `S_x`;
* `orbitNormalDiffeomorph`: the diffeomorphism `G ×_{G_x} V ≅ ν` for a representation `V ≅ S_x`;
* `exists_diffeomorph_orbitNormal`: such a `V` exists as an orthogonal representation.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology Function Manifold Module MulAction Filter TauCeti

open scoped ContDiff Manifold

namespace TopComb

open TwistedProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M] (x : M)

/-- The smooth structure of the homogeneous space `G/G_x`. -/
@[instance_reducible]
def orbitChartedSpace :
    ChartedSpace (Subgroup.QuotientModelSpace I (stabilizer G x)) (G ⧸ stabilizer G x) :=
  Subgroup.quotientChartedSpaceOfIsClosed I (isClosed_stabilizer_of_contMDiffSMul I IM x)

/-- The equivariant smooth embedding `G/G_x → M`, `g G_x ↦ g x`, with image the orbit of `x`. -/
def orbitEmbedding :
    letI := orbitChartedSpace I IM (G := G) x
    SmoothEmbedding 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)) IM ∞
      (G ⧸ stabilizer G x) M :=
  letI := orbitChartedSpace I IM (G := G) x
  ⟨⟨ofQuotientStabilizer G x,
    (isSmoothEmbedding_ofQuotientStabilizer I IM (G := G) x).isImmersion.contMDiff⟩,
    isSmoothEmbedding_ofQuotientStabilizer I IM (G := G) x⟩

/-- The orbit embedding is the map `g G_x ↦ g x`. -/
theorem orbitEmbedding_apply (q : G ⧸ stabilizer G x) :
    letI := orbitChartedSpace I IM (G := G) x
    orbitEmbedding I IM (G := G) x q = ofQuotientStabilizer G x q :=
  rfl

/-- The orbit embedding is equivariant. -/
theorem orbitEmbedding_smul (g : G) (q : G ⧸ stabilizer G x) :
    letI := orbitChartedSpace I IM (G := G) x
    orbitEmbedding I IM (G := G) x (g • q) = g • orbitEmbedding I IM (G := G) x q :=
  ofQuotientStabilizer_smul G x g q

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G] [CompactSpace G]
  [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [T2Space M] in
variable (G M) in
include I in
/-- The translations of a smooth action are smooth. -/
theorem contMDiffConstSMul_of_contMDiffSMul : ContMDiffConstSMul IM ∞ G M :=
  ⟨fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := I) g⟩

/-- The action of `G` on the total space of the normal bundle of the orbit of `x`. -/
@[instance_reducible]
def orbitNormalAction :
    letI := orbitChartedSpace I IM (G := G) x
    MulAction G (EmbeddingNormalBundle (orbitEmbedding I IM (G := G) x)) :=
  letI := orbitChartedSpace I IM (G := G) x
  haveI := Subgroup.isManifold_quotientOfIsClosed (I := I)
    (isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x)
  haveI := contMDiffConstSMul_of_contMDiffSMul I G IM M
  normalBundleAction (orbitEmbedding I IM (G := G) x) (orbitEmbedding_smul I IM x)

/-- The normal bundle of the orbit of `x` as a fibre bundle over `G/G_x`. -/
@[instance_reducible]
def orbitNormalFiberBundle :
    letI := orbitChartedSpace I IM (G := G) x
    FiberBundle (NormalModelSpace (Subgroup.QuotientModelSpace I (stabilizer G x)) EM)
      (EmbeddingNormalSpace (orbitEmbedding I IM (G := G) x)) :=
  letI := orbitChartedSpace I IM (G := G) x
  haveI := Subgroup.isManifold_quotientOfIsClosed (I := I)
    (isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x)
  normalFiberBundle (orbitEmbedding I IM (G := G) x)

/-- **The normal bundle of an orbit is a differentiable `G`-vector bundle** over `G/G_x`. -/
theorem isSmoothEquivariantVectorBundle_orbitNormal :
    letI := orbitChartedSpace I IM (G := G) x
    letI := orbitNormalFiberBundle I IM (G := G) x
    letI := orbitNormalAction I IM (G := G) x
    IsSmoothEquivariantVectorBundle I 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x))
      (NormalModelSpace (Subgroup.QuotientModelSpace I (stabilizer G x)) EM)
      (EmbeddingNormalSpace (orbitEmbedding I IM (G := G) x)) G := by
  have hcl := isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x
  let _ := orbitChartedSpace I IM (G := G) x
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hcl
  have := Subgroup.contMDiffSMul_quotientOfIsClosed (I := I) hcl
  have := contMDiffConstSMul_of_contMDiffSMul I G IM M
  exact isSmoothEquivariantVectorBundle_normal I _ (orbitEmbedding_smul I IM x)

/-- The tangent space of the embedded orbit at `e G_x` is the orbit tangent space `T_x(Gx)`. -/
theorem tangentRange_orbitEmbedding :
    letI := orbitChartedSpace I IM (G := G) x
    ((orbitEmbedding I IM (G := G) x).tangentRange ((1 : G) : G ⧸ stabilizer G x) (by simp) :
      Submodule ℝ EM) = orbitTangentSubspace I IM G x := by
  have hcl := isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x
  let _ := orbitChartedSpace I IM (G := G) x
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hcl
  have hπ := Subgroup.isSubmersion_quotientMk (I := I) hcl
  have hf := (orbitEmbedding I IM (G := G) x).contMDiff
  have hchain (u : TangentSpace I (1 : G)) : (mfderiv I IM (fun g : G ↦ g • x) 1 u : EM) =
      mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)) IM (orbitEmbedding I IM x)
        ((1 : G) : G ⧸ stabilizer G x) (mfderiv I
          𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x))
          (QuotientGroup.mk : G → G ⧸ stabilizer G x) 1 u) :=
    mfderiv_comp_apply (1 : G) (hf.mdifferentiable (by simp) _)
      (hπ.contMDiff.mdifferentiable (by simp) 1) u
  have h1 := range_mfderiv_smul_const (I := I) (I' := IM) x (1 : G)
  have h2 : ((InfinitesimalAction.fundamental I G IM M).orbitTangent ((1 : G) • x) :
      Submodule ℝ EM) = orbitTangentSubspace I IM G x :=
    congrArg (fun y : M ↦ (show Submodule ℝ EM from
      (InfinitesimalAction.fundamental I G IM M).orbitTangent y)) (one_smul G x)
  refine Eq.trans ?_ (h1.trans h2)
  ext v
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨u, rfl⟩ := hπ.surjective_mfderiv (by simp) 1 w
    exact ⟨u, (hchain u).trans hw⟩
  · rintro ⟨u, hu⟩
    exact ⟨_, (hchain u).symm.trans hu⟩

/-- **The fibre over `e G_x` of the normal bundle of the orbit** is the space
`S_x = T_x M / T_x(Gx)` of the slice representation. -/
def orbitNormalSpaceEquiv :
    letI := orbitChartedSpace I IM (G := G) x
    OrbitNormalSpace I IM G x ≃ₗ[ℝ]
      EmbeddingNormalSpace (orbitEmbedding I IM (G := G) x) ((1 : G) : G ⧸ stabilizer G x) :=
  letI := orbitChartedSpace I IM (G := G) x
  Submodule.quotEquivOfEq _ _ (tangentRange_orbitEmbedding I IM (G := G) x).symm

/-- The identification of the fibre over `e G_x` with `S_x` sends classes to classes. -/
theorem orbitNormalSpaceEquiv_mk (v : TangentSpace IM x) :
    letI := orbitChartedSpace I IM (G := G) x
    orbitNormalSpaceEquiv I IM (G := G) x (mkOrbitNormal I IM G x v) =
      (orbitEmbedding I IM (G := G) x).normalClass ((1 : G) : G ⧸ stabilizer G x) (by simp) v := by
  let _ := orbitChartedSpace I IM (G := G) x
  rw [SmoothEmbedding.normalClass_def]
  rfl

/-- The identification of the fibre over `e G_x` with `S_x` is equivariant for `G_x`. -/
theorem orbitNormalSpaceEquiv_smul (h : stabilizer G x) (u : OrbitNormalSpace I IM G x) :
    letI := orbitChartedSpace I IM (G := G) x
    letI := orbitNormalAction I IM (G := G) x
    (⟨((1 : G) : G ⧸ stabilizer G x), orbitNormalSpaceEquiv I IM x (h • u)⟩ :
      EmbeddingNormalBundle (orbitEmbedding I IM (G := G) x)) =
        (h : G) • ⟨((1 : G) : G ⧸ stabilizer G x), orbitNormalSpaceEquiv I IM x u⟩ := by
  have hcl := isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x
  let _ := orbitChartedSpace I IM (G := G) x
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hcl
  have := contMDiffConstSMul_of_contMDiffSMul I G IM M
  let _ := orbitNormalAction I IM (G := G) x
  obtain ⟨v, rfl⟩ := mkOrbitNormal_surjective I IM G x u
  rw [smul_mkOrbitNormal, orbitNormalSpaceEquiv_mk, orbitNormalSpaceEquiv_mk]
  refine Eq.trans ?_ (smul_mk_normalClass (orbitEmbedding I IM (G := G) x)
    (orbitEmbedding_smul I IM x) (h : G) _ _).symm
  have h1 : (isotropyTangentRepresentation I IM G x h v : EM) =
      mfderiv IM IM (fun y : M ↦ (h : G) • y) ((1 : G) • x) v :=
    (isotropyTangentRepresentation_apply_eq_mfderiv I IM G x h v).trans
      (congrArg (fun z ↦ (mfderiv IM IM (fun y : M ↦ (h : G) • y) z v : EM)) (one_smul G x).symm)
  have key : ∀ (q : G ⧸ stabilizer G x) (w w' : EM), ((1 : G) : G ⧸ stabilizer G x) = q →
      w = w' → (⟨((1 : G) : G ⧸ stabilizer G x),
        (orbitEmbedding I IM (G := G) x).normalClass _ (by simp) w⟩ :
          EmbeddingNormalBundle (orbitEmbedding I IM (G := G) x)) =
        ⟨q, (orbitEmbedding I IM (G := G) x).normalClass _ (by simp) w'⟩ := by
    rintro q w w' rfl rfl
    rfl
  exact key _ _ _ (coe_smul_coset_one h).symm h1

variable [T2Space G]

section Diffeomorph

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction (stabilizer G x) V]
  (hV : IsSmoothSubgroupAction I 𝓘(ℝ, V) V
    (isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x))
  (e : V ≃ₗ[ℝ] OrbitNormalSpace I IM G x)
  (he : ∀ (h : stabilizer G x) (v : V), e (h • v) = h • e v)

omit [FiniteDimensional ℝ V] [T2Space G] in
include he in
/-- The identification of `V` with the fibre over `e G_x` is equivariant for `G_x`. -/
theorem orbitNormalSpaceEquiv_trans_smul (h : stabilizer G x) (v : V) :
    letI := orbitChartedSpace I IM (G := G) x
    letI := orbitNormalAction I IM (G := G) x
    (⟨((1 : G) : G ⧸ stabilizer G x), e.trans (orbitNormalSpaceEquiv I IM x) (h • v)⟩ :
      EmbeddingNormalBundle (orbitEmbedding I IM (G := G) x)) =
        (h : G) • ⟨((1 : G) : G ⧸ stabilizer G x),
          e.trans (orbitNormalSpaceEquiv I IM x) v⟩ := by
  refine Eq.trans ?_ (orbitNormalSpaceEquiv_smul I IM x h (e v))
  exact congrArg (fun u ↦ TotalSpace.mk _ (orbitNormalSpaceEquiv I IM x u)) (he h v)

/-- **The normal bundle of an orbit** (T. tom Dieck, *Transformation Groups*, p. 70), smooth
version. Let the compact Lie group `G` act smoothly on `M`, let `x ∈ M`, and let `V` be a
representation of `G_x` which is isomorphic to the slice representation `S_x = T_x M / T_x(Gx)`.
Then `[g, v] ↦ g v` is a diffeomorphism of `G ×_{G_x} V` with the total space of the normal bundle
of the orbit `G/G_x → M`. -/
def orbitNormalDiffeomorph :
    letI := orbitChartedSpace I IM (G := G) x
    letI := orbitNormalFiberBundle I IM (G := G) x
    letI := smoothChartedSpace I hV
    TwistedProduct (stabilizer G x) V
      ≃ₘ^∞⟮𝓘(ℝ, SmoothModelSpace I (stabilizer G x) V),
        𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)).prod
          𝓘(ℝ, NormalModelSpace (Subgroup.QuotientModelSpace I (stabilizer G x)) EM)⟯
      EmbeddingNormalBundle (orbitEmbedding I IM (G := G) x) :=
  letI := orbitChartedSpace I IM (G := G) x
  haveI := Subgroup.isManifold_quotientOfIsClosed (I := I)
    (isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x)
  letI := orbitNormalFiberBundle I IM (G := G) x
  letI := orbitNormalAction I IM (G := G) x
  haveI := vectorBundle_normal (orbitEmbedding I IM (G := G) x)
  haveI := contMDiffVectorBundle_normal (orbitEmbedding I IM (G := G) x)
  fibreExtensionDiffeomorph (E := EmbeddingNormalSpace (orbitEmbedding I IM (G := G) x))
    (e.trans (orbitNormalSpaceEquiv I IM x)) (orbitNormalSpaceEquiv_trans_smul I IM x e he) hV
    (isSmoothEquivariantVectorBundle_orbitNormal I IM x) (fun _ ↦ mem_of_smul_coset_one_eq)
    exists_smul_coset_one_eq
    (isSubmersion_smul_coset_one I (isClosed_stabilizer_of_contMDiffSMul I IM x))

/-- The diffeomorphism `orbitNormalDiffeomorph` on classes. -/
theorem orbitNormalDiffeomorph_mk (g : G) (v : V) :
    letI := orbitChartedSpace I IM (G := G) x
    letI := orbitNormalFiberBundle I IM (G := G) x
    letI := orbitNormalAction I IM (G := G) x
    letI := smoothChartedSpace I hV
    orbitNormalDiffeomorph I IM x hV e he (TwistedProduct.mk g v) =
      g • (⟨((1 : G) : G ⧸ stabilizer G x), orbitNormalSpaceEquiv I IM x (e v)⟩ :
        EmbeddingNormalBundle (orbitEmbedding I IM (G := G) x)) :=
  letI := orbitChartedSpace I IM (G := G) x
  letI := orbitNormalAction I IM (G := G) x
  fibreExtension_mk (E := EmbeddingNormalSpace (orbitEmbedding I IM (G := G) x))
    (e.trans (orbitNormalSpaceEquiv I IM x)) (orbitNormalSpaceEquiv_trans_smul I IM x e he) g v

/-- The diffeomorphism `orbitNormalDiffeomorph` is equivariant. -/
theorem orbitNormalDiffeomorph_smul (g : G) (z : TwistedProduct (stabilizer G x) V) :
    letI := orbitChartedSpace I IM (G := G) x
    letI := orbitNormalFiberBundle I IM (G := G) x
    letI := orbitNormalAction I IM (G := G) x
    letI := smoothChartedSpace I hV
    orbitNormalDiffeomorph I IM x hV e he (g • z) =
      g • orbitNormalDiffeomorph I IM x hV e he z :=
  letI := orbitChartedSpace I IM (G := G) x
  letI := orbitNormalAction I IM (G := G) x
  fibreExtension_smul (E := EmbeddingNormalSpace (orbitEmbedding I IM (G := G) x))
    (e.trans (orbitNormalSpaceEquiv I IM x)) (orbitNormalSpaceEquiv_trans_smul I IM x e he) g z

/-- The diffeomorphism `orbitNormalDiffeomorph` covers the identity of `G/G_x`. -/
theorem proj_orbitNormalDiffeomorph (z : TwistedProduct (stabilizer G x) V) :
    letI := orbitChartedSpace I IM (G := G) x
    letI := orbitNormalFiberBundle I IM (G := G) x
    letI := smoothChartedSpace I hV
    (orbitNormalDiffeomorph I IM x hV e he z).proj = twistedProj z := by
  let _ := orbitChartedSpace I IM (G := G) x
  let _ := orbitNormalFiberBundle I IM (G := G) x
  let _ := orbitNormalAction I IM (G := G) x
  let _ := smoothChartedSpace I hV
  obtain ⟨g, v, rfl⟩ := mk_surjective z
  rw [orbitNormalDiffeomorph_mk, twistedProj_mk]
  refine ((isSmoothEquivariantVectorBundle_orbitNormal I IM x).proj_smul g _).trans ?_
  exact congrArg QuotientGroup.mk (mul_one g)

include he in
/-- The diffeomorphism `orbitNormalDiffeomorph` with its properties. -/
theorem exists_diffeomorph_orbitNormal_of_equiv :
    letI := orbitChartedSpace I IM (G := G) x
    letI := orbitNormalFiberBundle I IM (G := G) x
    letI := orbitNormalAction I IM (G := G) x
    letI := smoothChartedSpace I hV
    ∃ Φ : TwistedProduct (stabilizer G x) V
        ≃ₘ^∞⟮𝓘(ℝ, SmoothModelSpace I (stabilizer G x) V),
          𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)).prod
            𝓘(ℝ, NormalModelSpace (Subgroup.QuotientModelSpace I (stabilizer G x)) EM)⟯
        EmbeddingNormalBundle (orbitEmbedding I IM (G := G) x),
      (∀ (g : G) (z), Φ (g • z) = g • Φ z) ∧ (∀ z, (Φ z).proj = twistedProj z) ∧
      ∀ (g : G) (v), Φ (TwistedProduct.mk g v) =
        g • ⟨((1 : G) : G ⧸ stabilizer G x), orbitNormalSpaceEquiv I IM x (e v)⟩ :=
  ⟨orbitNormalDiffeomorph I IM x hV e he, orbitNormalDiffeomorph_smul I IM x hV e he,
    proj_orbitNormalDiffeomorph I IM x hV e he, orbitNormalDiffeomorph_mk I IM x hV e he⟩

end Diffeomorph

omit [T2Space G] in
/-- The slice representation `S_x = T_x M / T_x(Gx)` is isomorphic to an orthogonal representation
of `G_x`. -/
theorem exists_orthogonal_equiv_orbitNormalSpace [SecondCountableTopology M] :
    ∃ (m : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ) (_ : Continuous ρ)
      (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] OrbitNormalSpace I IM G x),
      ∀ (h : stabilizer G x) (v), e (orthogonalOp ρ h v) = h • e v := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨m, ρ, hρ, φ, hφ, h0⟩ := exists_isSmoothTube I IM (G := G) x
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  have : ContinuousSMul (stabilizer G x) (EuclideanSpace ℝ (Fin m)) :=
    continuousSMul_orthogonalMulAction ρ hρ
  obtain ⟨e, -, he⟩ := hφ.exists_equiv_orbitNormalSpace h0
  exact ⟨m, ρ, hρ, e, he⟩

/-- **The normal bundle of an orbit** (T. tom Dieck, *Transformation Groups*, p. 70), with an
orthogonal representation. There are an orthogonal representation `ρ` of `G_x` on some `ℝᵐ`, an
equivariant isomorphism `e : ℝᵐ ≅ S_x = T_x M / T_x(Gx)`, and an equivariant diffeomorphism of
`G ×_{G_x} ℝᵐ` with the total space of the normal bundle of the orbit `G/G_x → M`, given by
`[g, v] ↦ g e(v)`. -/
theorem exists_diffeomorph_orbitNormal [SecondCountableTopology M] :
    letI := orbitChartedSpace I IM (G := G) x
    letI := orbitNormalFiberBundle I IM (G := G) x
    letI := orbitNormalAction I IM (G := G) x
    ∃ (m : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ)
      (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] OrbitNormalSpace I IM G x),
      (∀ (h : stabilizer G x) (v), e (orthogonalOp ρ h v) = h • e v) ∧
      letI := orthogonalDistribMulAction ρ
      letI := smoothChartedSpace I (isSmoothSubgroupAction_orthogonal I
        (isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x) ρ hρ)
      ∃ Φ : TwistedProduct (stabilizer G x) (EuclideanSpace ℝ (Fin m))
          ≃ₘ^∞⟮𝓘(ℝ, SmoothModelSpace I (stabilizer G x) (EuclideanSpace ℝ (Fin m))),
            𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)).prod
              𝓘(ℝ, NormalModelSpace (Subgroup.QuotientModelSpace I (stabilizer G x)) EM)⟯
          EmbeddingNormalBundle (orbitEmbedding I IM (G := G) x),
        (∀ (g : G) (z), Φ (g • z) = g • Φ z) ∧ (∀ z, (Φ z).proj = twistedProj z) ∧
        ∀ (g : G) (v), Φ (TwistedProduct.mk g v) =
          g • ⟨((1 : G) : G ⧸ stabilizer G x), orbitNormalSpaceEquiv I IM x (e v)⟩ := by
  refine Exists.imp (fun m ↦ Exists.imp fun ρ ↦ Exists.imp fun hρ ↦ Exists.imp fun e he ↦ ⟨he, ?_⟩)
    (exists_orthogonal_equiv_orbitNormalSpace I IM (G := G) x)
  let _ := orthogonalDistribMulAction ρ
  exact exists_diffeomorph_orbitNormal_of_equiv I IM x
    (isSmoothSubgroupAction_orthogonal I (isClosed_stabilizer_of_contMDiffSMul I IM x) ρ hρ)
    e.toLinearEquiv he

end TopComb
