module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.NormalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Trivial
public import TopComb.TransformationGroups.Mostow
public import TopComb.TransformationGroups.SmoothBundles.EmbeddingNormalBundle
public import TopComb.TransformationGroups.SmoothBundles.TangentBundle
public import TopComb.TransformationGroups.SmoothBundles.WhitneySum
public import TopComb.TransformationGroups.StrataDimension

/-!
# The normal bundle is inverse to the tangent bundle

Let the compact Lie group `G` act smoothly on the manifold `A`, let `V` be a finite-dimensional real
representation of `G`, and let `f : A → V` be an equivariant smooth embedding. The normal bundle `ν`
of `f` is inverse to the tangent bundle of `A`: the Whitney sum `TA ⊕ ν` is isomorphic, as a
differentiable `G`-vector bundle, to the trivial bundle `A × V → A` with the action
`g (x, v) = (g x, g v)` (T. tom Dieck, *Transformation Groups*, p. 69).

The isomorphism is `(u, w) ↦ df(u) + σ(w)`, where `σ` sends a normal class to its representative
which is orthogonal to the tangent space for a `G`-invariant inner product on `V`.

* `normalLift f e x`: the linear map `σ` over `x`, for a linear coordinate system `e` of `V` in a
  Euclidean space;
* `tangentNormalEquiv f e x`: the isomorphism `T_x A ⊕ ν_x ≅ V`;
* `tangentNormalDiffeomorph f e`: the diffeomorphism `TA ⊕ ν ≅ A × V`;
* `exists_tangent_whitneySum_normal`: the equivariant statement.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology Function Manifold Module MulAction TauCeti

open scoped ContDiff Manifold

namespace TopComb

section Splitting

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (f : SmoothEmbedding IA 𝓘(ℝ, V) ∞ A V)
  {m : ℕ} (e : V ≃L[ℝ] EuclideanSpace ℝ (Fin m))

/-- The differential `T_x A → V` of an embedding `f : A → V`. -/
def embeddingDifferential (x : A) : EA →L[ℝ] V := mfderiv IA 𝓘(ℝ, V) f x

omit [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] [FiniteDimensional ℝ V] in
/-- The differential of an embedding is injective. -/
theorem injective_embeddingDifferential (x : A) : Injective (embeddingDifferential f x) :=
  f.isImmersion.mfderiv_injective (by simp) x

/-- The endomorphism of `V` which corresponds under `e` to the orthogonal projection onto the
complement of the tangent space of `A` at `x`. -/
def embeddingNormalPart (x : A) : V →L[ℝ] V :=
  e.symm.toContinuousLinearMap ∘L (normalSubspace IA (e ∘ f) x).starProjection ∘L
    e.toContinuousLinearMap

omit [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] [FiniteDimensional ℝ V] in
private theorem mfderiv_comp_equiv (x : A) :
    (mfderiv IA 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (e ∘ f) x : EA →L[ℝ] EuclideanSpace ℝ (Fin m)) =
      e.toContinuousLinearMap ∘L embeddingDifferential f x := by
  have h := mfderiv_comp x (e.toContinuousLinearMap.contMDiff (n := ∞)
    |>.mdifferentiable (by simp) (f x)) (f.contMDiff.mdifferentiable (by simp) x)
  rw [ContinuousLinearMap.mfderiv_eq] at h
  exact h

omit [IsManifold IA ∞ A] [FiniteDimensional ℝ V] in
/-- The normal part of `v` in terms of the image of the tangent space of `A` at `x`. -/
theorem embeddingNormalPart_apply (x : A) (v : V) :
    embeddingNormalPart f e x v = e.symm ((e.toContinuousLinearMap ∘L
      embeddingDifferential f x).rangeᗮ.starProjection (e v)) := by
  have key : ∀ (S T : Submodule ℝ (EuclideanSpace ℝ (Fin m))), S = T →
      e.symm (S.starProjection (e v)) = e.symm (T.starProjection (e v)) := by
    rintro S T rfl
    rfl
  refine key _ _ ?_
  rw [normalSubspace, mfderiv_comp_equiv]
  rfl

omit [IsManifold IA ∞ A] [FiniteDimensional ℝ V] in
/-- `v` and its normal part differ by a tangent vector. -/
theorem sub_embeddingNormalPart_mem (x : A) (v : V) :
    v - embeddingNormalPart f e x v ∈ (embeddingDifferential f x).range := by
  set K := (e.toContinuousLinearMap ∘L embeddingDifferential f x).range with hK
  have h : e v - Kᗮ.starProjection (e v) ∈ K := by
    rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel]
    exact K.starProjection_apply_mem _
  obtain ⟨u, hu⟩ := h
  refine ⟨u, e.injective (Eq.trans hu ?_)⟩
  rw [map_sub, embeddingNormalPart_apply, e.apply_symm_apply]

omit [IsManifold IA ∞ A] [FiniteDimensional ℝ V] in
/-- The normal part of a tangent vector is zero. -/
theorem embeddingNormalPart_embeddingDifferential (x : A) (u : EA) :
    embeddingNormalPart f e x (embeddingDifferential f x u) = 0 := by
  rw [embeddingNormalPart_apply]
  set K := (e.toContinuousLinearMap ∘L embeddingDifferential f x).range
  have h : Kᗮ.starProjection (e (embeddingDifferential f x u)) = 0 := by
    rw [Submodule.starProjection_orthogonal_val, sub_eq_zero]
    exact (K.starProjection_eq_self_iff.2 ⟨u, rfl⟩).symm
  rw [h, map_zero]

omit [IsManifold IA ∞ A] [FiniteDimensional ℝ V] in
/-- The normal part of `v` is the only vector `w` which is orthogonal to the tangent space and for
which `v - w` is a tangent vector. -/
theorem embeddingNormalPart_eq (x : A) {v w : V} (h : v - w ∈ (embeddingDifferential f x).range)
    (hw : ∀ u, inner ℝ (e (embeddingDifferential f x u)) (e w) = 0) :
    embeddingNormalPart f e x v = w := by
  obtain ⟨u, hu⟩ := h
  have h1 : embeddingNormalPart f e x (v - w) = 0 := by
    rw [← hu]
    exact embeddingNormalPart_embeddingDifferential f e x u
  have h2 : embeddingNormalPart f e x w = w := by
    rw [embeddingNormalPart_apply, Submodule.starProjection_eq_self_iff.2, e.symm_apply_apply]
    rintro _ ⟨u, rfl⟩
    exact hw u
  rw [map_sub, h2, sub_eq_zero] at h1
  exact h1

omit [IsManifold IA ∞ A] [FiniteDimensional ℝ V] in
/-- The normal part of `v` is orthogonal to the tangent space. -/
theorem inner_embeddingNormalPart (x : A) (u : EA) (v : V) :
    inner ℝ (e (embeddingDifferential f x u)) (e (embeddingNormalPart f e x v)) = 0 := by
  rw [embeddingNormalPart_apply, e.apply_symm_apply]
  set K := (e.toContinuousLinearMap ∘L embeddingDifferential f x).range
  exact (Submodule.mem_orthogonal K _).1 (Kᗮ.starProjection_apply_mem (e v)) _ ⟨u, rfl⟩

/-- The linear map `σ : ν_x → V` which sends the class of `v` to the normal part of `v`. -/
def normalLift (x : A) : EmbeddingNormalSpace f x →ₗ[ℝ] V :=
  (f.tangentRange x (by simp)).liftQ (embeddingNormalPart f e x).toLinearMap (by
    rintro _ ⟨u, rfl⟩
    exact embeddingNormalPart_embeddingDifferential f e x u)

omit [IsManifold IA ∞ A] [FiniteDimensional ℝ V] in
/-- The map `σ` on classes. -/
theorem normalLift_normalClass (x : A) (v : V) :
    normalLift f e x (f.normalClass x (by simp) v) = embeddingNormalPart f e x v := by
  rw [SmoothEmbedding.normalClass_def]
  exact Submodule.liftQ_apply _ _ _

omit [IsManifold IA ∞ A] [FiniteDimensional ℝ V] in
/-- The map `σ` is a section of the projection of `V` to the normal space. -/
theorem normalClass_normalLift (x : A) (w : EmbeddingNormalSpace f x) :
    f.normalClass x (by simp) (normalLift f e x w) = w := by
  obtain ⟨v, rfl⟩ := f.normalClass_surjective x (by simp) w
  refine (congrArg (f.normalClass x (by simp)) (normalLift_normalClass f e x v)).trans ?_
  exact ((f.normalClass_eq_iff x (by simp) _ _).2 (sub_embeddingNormalPart_mem f e x v)).symm

/-- The linear map `T_x A ⊕ ν_x → V`, `(u, w) ↦ df(u) + σ(w)`. -/
def tangentNormalMap (x : A) :
    TangentSpace IA x × EmbeddingNormalSpace f x →ₗ[ℝ] V :=
  LinearMap.coprod (embeddingDifferential f x).toLinearMap (normalLift f e x)

omit [IsManifold IA ∞ A] [FiniteDimensional ℝ V] in
/-- The linear map `(u, w) ↦ df(u) + σ(w)` is bijective. -/
theorem bijective_tangentNormalMap (x : A) : Bijective (tangentNormalMap f e x) := by
  have hzero (u : EA) : f.normalClass x (by simp) (embeddingDifferential f x u) = 0 :=
    (f.normalClass_eq_zero_iff x (by simp) _).2 ⟨u, rfl⟩
  constructor
  · refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨u, w⟩ h
    replace h : embeddingDifferential f x u + normalLift f e x w = 0 := h
    have h1 := congrArg (f.normalClass x (by simp)) h
    have h2 : w = 0 := by
      refine Eq.trans ?_ (h1.trans (map_zero _))
      refine Eq.trans ?_ (map_add (f.normalClass x (by simp)) _ _).symm
      exact ((congrArg₂ (· + ·) (hzero u) (normalClass_normalLift f e x w)).trans
        (zero_add w)).symm
    subst h2
    rw [map_zero, add_zero] at h
    exact Prod.ext (injective_embeddingDifferential f x (h.trans (map_zero _).symm)) rfl
  · intro v
    obtain ⟨u, hu⟩ := sub_embeddingNormalPart_mem f e x v
    refine ⟨(u, f.normalClass x (by simp) v), ?_⟩
    exact (congrArg₂ (· + ·) hu (normalLift_normalClass f e x v)).trans (sub_add_cancel _ _)

/-- **The isomorphism `T_x A ⊕ ν_x ≅ V`**, `(u, w) ↦ df(u) + σ(w)`. -/
def tangentNormalEquiv (x : A) : (TangentSpace IA x × EmbeddingNormalSpace f x) ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective _ (bijective_tangentNormalMap f e x)

omit [IsManifold IA ∞ A] [FiniteDimensional ℝ V] in
/-- The isomorphism `T_x A ⊕ ν_x ≅ V` in formulas. -/
theorem tangentNormalEquiv_apply (x : A) (u : TangentSpace IA x) (w : EmbeddingNormalSpace f x) :
    tangentNormalEquiv f e x (u, w) = embeddingDifferential f x u + normalLift f e x w :=
  rfl

/-! ### Smoothness -/

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ V] in
/-- The differential `TA → V` is smooth. -/
theorem contMDiff_embeddingDifferential :
    ContMDiff (IA.prod 𝓘(ℝ, EA)) 𝓘(ℝ, V) ∞
      fun p : TangentBundle IA A ↦ embeddingDifferential f p.proj p.2 :=
  (contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℝ, V)).comp
    (f.contMDiff.contMDiff_tangentMap (by simp))

variable [IA.Boundaryless]

/-- The map `σ : ν → V` is smooth. -/
theorem contMDiff_normalLift :
    letI := normalFiberBundle f
    ContMDiff (IA.prod 𝓘(ℝ, NormalModelSpace EA V)) 𝓘(ℝ, V) ∞
      fun p : EmbeddingNormalBundle f ↦ normalLift f e p.proj p.2 := by
  let _ := normalFiberBundle f
  have := isManifold_add_one IA A
  have := isManifold_add_one 𝓘(ℝ, V) V
  refine (f.contMDiff_normalBundle_iff (P := NormalModelSpace EA V) (m := ∞) (by simp) (by simp)
    finrank_euclideanSpace_fin _).2 ?_
  have hf' : ContMDiff IA 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (∞ + 1) (e ∘ f) :=
    e.toContinuousLinearMap.contMDiff.comp f.contMDiff
  have hinj (x : A) : Injective (mfderiv IA 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (e ∘ f) x) := by
    rw [mfderiv_comp_equiv]
    exact e.injective.comp (injective_embeddingDifferential f x)
  have hP : ContMDiff IA 𝓘(ℝ, V →L[ℝ] V) ∞ (embeddingNormalPart f e) :=
    contMDiff_const.clm_comp ((contMDiff_normalSubspace_starProjection hf' hinj).clm_comp
      contMDiff_const)
  have hlift : ContMDiff (IA.prod 𝓘(ℝ, V)) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞
      (fun p : TotalSpace V ((f : A → V) *ᵖ (TangentSpace 𝓘(ℝ, V))) ↦ Bundle.Pullback.lift f p) :=
    ((Bundle.Pullback.contMDiff_iff f f.contMDiff).1 contMDiff_id).2
  have hv : ContMDiff (IA.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
      (fun p : TotalSpace V ((f : A → V) *ᵖ (TangentSpace 𝓘(ℝ, V))) ↦ (p.2 : V)) :=
    (contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℝ, V)).comp hlift
  refine ((hP.comp (Bundle.contMDiff_proj _)).clm_apply hv).congr fun p ↦ ?_
  rw [comp_apply, f.normalQuotientMap_apply]
  exact normalLift_normalClass f e p.proj p.2

omit [IsManifold IA ∞ A] [FiniteDimensional ℝ V] [IA.Boundaryless] in
/-- The map `σ` is continuous on the fibres. -/
theorem continuous_normalLift (x : A) : Continuous (normalLift f e x) := by
  refine (f.isQuotientMap_normalClassL x (by simp)).continuous_iff.2 ?_
  refine (embeddingNormalPart f e x).continuous.congr fun v ↦ ?_
  exact ((congrArg (normalLift f e x) (f.normalClassL_apply x (by simp) v)).trans
    (normalLift_normalClass f e x v)).symm

/-- The isomorphism `T_x A ⊕ ν_x ≅ V` as an isomorphism of topological vector spaces. -/
def tangentNormalContinuousEquiv (x : A) :
    (TangentSpace IA x × EmbeddingNormalSpace f x) ≃L[ℝ] V where
  toLinearEquiv := tangentNormalEquiv f e x
  continuous_toFun := ((embeddingDifferential f x).continuous.comp continuous_fst).add
    ((continuous_normalLift f e x).comp continuous_snd)
  continuous_invFun :=
    (tangentNormalEquiv f e x).symm.toLinearMap.continuous_of_finiteDimensional

/-- The map `(x, (u, w)) ↦ df(u) + σ(w)` is smooth. -/
theorem contMDiff_tangentNormalEquiv :
    letI := normalFiberBundle f
    ContMDiff (IA.prod 𝓘(ℝ, EA × NormalModelSpace EA V)) 𝓘(ℝ, V) ∞
      fun p : TotalSpace (EA × NormalModelSpace EA V)
        (TangentSpace IA (M := A) ×ᵇ EmbeddingNormalSpace f) ↦
          tangentNormalEquiv f e p.proj p.2 := by
  let _ := normalFiberBundle f
  have h1 := (contMDiff_embeddingDifferential f).comp (Bundle.Prod.contMDiff_fst (n := ∞)
    (I := IA) (F₁ := EA) (E₁ := TangentSpace IA (M := A)) (F₂ := NormalModelSpace EA V)
    (E₂ := EmbeddingNormalSpace f))
  have h2 := (contMDiff_normalLift f e).comp (Bundle.Prod.contMDiff_snd (n := ∞)
    (I := IA) (F₁ := EA) (E₁ := TangentSpace IA (M := A)) (F₂ := NormalModelSpace EA V)
    (E₂ := EmbeddingNormalSpace f))
  exact h1.add h2

/-- **The Whitney sum of the tangent bundle and the normal bundle is trivial.** The map
`(x, (u, w)) ↦ (x, df(u) + σ(w))` is a diffeomorphism `TA ⊕ ν ≅ A × V`. -/
def tangentNormalDiffeomorph :
    letI := normalFiberBundle f
    TotalSpace (EA × NormalModelSpace EA V) (TangentSpace IA (M := A) ×ᵇ EmbeddingNormalSpace f)
      ≃ₘ^∞⟮IA.prod 𝓘(ℝ, EA × NormalModelSpace EA V), IA.prod 𝓘(ℝ, V)⟯ A × V :=
  letI := normalFiberBundle f
  haveI := vectorBundle_normal f
  haveI := contMDiffVectorBundle_normal f
  (bundleDiffeomorph (IB := IA) (n := ∞) (F₁ := EA × NormalModelSpace EA V) (F₂ := V)
    (E₂ := Trivial A V) (tangentNormalContinuousEquiv f e)
    (Bundle.Trivial.contMDiff_mk_iff.2
      ⟨Bundle.contMDiff_proj _, contMDiff_tangentNormalEquiv f e⟩)).trans
        (Bundle.Trivial.diffeomorphProd IA A V ∞)

/-- The diffeomorphism `TA ⊕ ν ≅ A × V` in formulas. -/
theorem tangentNormalDiffeomorph_apply
    (p : TotalSpace (EA × NormalModelSpace EA V)
      (TangentSpace IA (M := A) ×ᵇ EmbeddingNormalSpace f)) :
    letI := normalFiberBundle f
    tangentNormalDiffeomorph f e p =
      (p.proj, embeddingDifferential f p.proj p.2.1 + normalLift f e p.proj p.2.2) := by
  let _ := normalFiberBundle f
  have := vectorBundle_normal f
  have := contMDiffVectorBundle_normal f
  rw [tangentNormalDiffeomorph, Diffeomorph.coe_trans, comp_apply, bundleDiffeomorph_apply,
    Bundle.Trivial.diffeomorphProd_apply]
  rfl

end Splitting

/-! ### The action of the group -/

section Action

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [IA.Boundaryless]
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  [MulAction G A] [ContMDiffConstSMul IA ∞ G A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContMDiffConstSMul 𝓘(ℝ, V) ∞ G V]
  {f : SmoothEmbedding IA 𝓘(ℝ, V) ∞ A V} (hf : ∀ (g : G) (x : A), f (g • x) = g • f x)
  {m : ℕ} {e : V ≃L[ℝ] EuclideanSpace ℝ (Fin m)} {σ : G →* Matrix.orthogonalGroup (Fin m) ℝ}
  (he : ∀ (g : G) (v : V), e (g • v) = orthogonalOp σ g (e v))

omit [TopologicalSpace G] [FiniteDimensional ℝ V] in
/-- The differential of a translation of the representation `V` is this translation. -/
theorem mfderiv_smul_linear (g : G) (v w : V) :
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y : V ↦ g • y) v w : V) = g • w := by
  have hg : Continuous fun y : V ↦ g • y :=
    (ContMDiffConstSMul.contMDiff_const_smul (I := 𝓘(ℝ, V)) (n := ∞) g).continuous
  let L : V →L[ℝ] V := ⟨DistribSMul.toLinearMap ℝ V g, hg⟩
  exact congrArg (fun T : V →L[ℝ] V ↦ T w) (L.mfderiv_eq (x := v))

omit [TopologicalSpace G] [FiniteDimensional ℝ EA] [IA.Boundaryless] [FiniteDimensional ℝ V] in
include hf in
/-- The differential `TA → V` of an equivariant embedding is equivariant. -/
theorem embeddingDifferential_smul (g : G) (p : TangentBundle IA A) :
    embeddingDifferential f (g • p).proj (g • p).2 = g • embeddingDifferential f p.proj p.2 := by
  have hg : MDifferentiable IA IA (fun y : A ↦ g • y) :=
    ContMDiffConstSMul.mdifferentiable_const_smul (n := ∞) (by simp) g
  have hg' : MDifferentiable 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y : V ↦ g • y) :=
    ContMDiffConstSMul.mdifferentiable_const_smul (n := ∞) (by simp) g
  have hfd : MDifferentiable IA 𝓘(ℝ, V) f := f.contMDiff.mdifferentiable (by simp)
  have h1 := congrFun (tangentMap_comp hfd hg) p
  have h2 := congrFun (tangentMap_comp hg' hfd) p
  have h3 : (f ∘ fun y : A ↦ g • y) = (fun y : V ↦ g • y) ∘ f := funext fun x ↦ hf g x
  rw [h3, h2] at h1
  have h4 : embeddingDifferential f (g • p).proj (g • p).2 =
      (tangentMap IA 𝓘(ℝ, V) f (g • p)).2 := rfl
  rw [h4, TangentBundle.smul_eq_tangentMap]
  refine (congrArg (fun q : TangentBundle 𝓘(ℝ, V) V ↦ (q.2 : V)) h1).symm.trans ?_
  exact mfderiv_smul_linear g _ _

omit [TopologicalSpace G] [IA.Boundaryless] [FiniteDimensional ℝ V] in
include hf he in
/-- The normal part of `g v` at `g x` is `g` times the normal part of `v` at `x`. -/
theorem embeddingNormalPart_smul (g : G) (x : A) (v : V) :
    embeddingNormalPart f e (g • x) (g • v) = g • embeddingNormalPart f e x v := by
  refine embeddingNormalPart_eq f e (g • x) ?_ fun u ↦ ?_
  · obtain ⟨u, hu⟩ := sub_embeddingNormalPart_mem f e x v
    have h1 := embeddingDifferential_smul hf g ⟨x, u⟩
    have h2 := TangentBundle.proj_smul g (⟨x, u⟩ : TangentBundle IA A)
    generalize g • (⟨x, u⟩ : TangentBundle IA A) = q at h1 h2
    obtain ⟨y, w⟩ := q
    change y = g • x at h2
    subst h2
    refine ⟨w, h1.trans ?_⟩
    rw [← smul_sub]
    exact congrArg (g • ·) hu
  · obtain ⟨p, hp⟩ : ∃ p : TangentBundle IA A, g • p = ⟨g • x, u⟩ :=
      ⟨g⁻¹ • ⟨g • x, u⟩, smul_inv_smul g _⟩
    have h1 : p.proj = x := smul_left_cancel g
      ((TangentBundle.proj_smul g p).symm.trans (congrArg TotalSpace.proj hp))
    have h2 : embeddingDifferential f (g • x) u = g • embeddingDifferential f p.proj p.2 := by
      rw [← embeddingDifferential_smul hf g p, hp]
    obtain ⟨y, w⟩ := p
    subst h1
    rw [h2, he, he, inner_orthogonalOp_apply]
    exact inner_embeddingNormalPart f e y w v

omit [TopologicalSpace G] [IA.Boundaryless] [FiniteDimensional ℝ V] in
include he in
/-- The map `σ : ν → V` is equivariant. -/
theorem normalLift_smul (g : G) (p : EmbeddingNormalBundle f) :
    letI := normalBundleAction f hf
    normalLift f e (g • p).proj (g • p).2 = g • normalLift f e p.proj p.2 := by
  let _ := normalBundleAction f hf
  obtain ⟨x, w⟩ := p
  obtain ⟨v, rfl⟩ : ∃ v : V, f.normalClass x (by simp) v = w :=
    f.normalClass_surjective x (by simp) w
  have key : ∀ q : EmbeddingNormalBundle f, q = ⟨g • x, f.normalClass (g • x) (by simp)
      (tangentSpaceCast 𝓘(ℝ, V) (g • f x) (f (g • x))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y : V ↦ g • y) (f x) v))⟩ →
      normalLift f e q.proj q.2 = embeddingNormalPart f e (g • x) (g • v : V) := by
    rintro q rfl
    refine (normalLift_normalClass f e (g • x) _).trans ?_
    exact congrArg (embeddingNormalPart f e (g • x)) (mfderiv_smul_linear g (f x) v)
  refine (key _ (smul_mk_normalClass f hf g x v)).trans ?_
  refine (embeddingNormalPart_smul hf he g x v).trans ?_
  exact congrArg (fun w : V ↦ g • w) (normalLift_normalClass f e x v).symm

end Action

/-! ### The equivariant statement -/

/-- A finite-dimensional real representation of a compact group is isomorphic to an orthogonal
representation. -/
theorem exists_orthogonalOp_of_continuousSMul (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V] :
    ∃ (m : ℕ) (σ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (e : V ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
      Continuous σ ∧ ∀ (g : G) (v : V), e (g • v) = orthogonalOp σ g (e v) := by
  let τ : ContRepresentation ℝ G V := ⟨
    { toFun := fun g ↦ ⟨DistribSMul.toLinearMap ℝ V g, continuous_const_smul g⟩
      map_one' := by ext v; exact one_smul G v
      map_mul' := fun g h ↦ by ext v; exact mul_smul g h v }⟩
  exact exists_orthogonalOp_of_contRepresentation τ
    (continuous_clm_apply.2 fun v ↦ continuous_id.smul continuous_const)

section Equivariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [IA.Boundaryless]
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  [MulAction G A] [ContMDiffConstSMul IA ∞ G A]
  [ContMDiffSMul I IA ∞ G A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContMDiffConstSMul 𝓘(ℝ, V) ∞ G V]
  [ContMDiffSMul I 𝓘(ℝ, V) ∞ G V]
  (f : SmoothEmbedding IA 𝓘(ℝ, V) ∞ A V) (hf : ∀ (g : G) (x : A), f (g • x) = g • f x)

/-- The action of `G` on the Whitney sum of the tangent bundle of `A` and the normal bundle of an
equivariant embedding `f : A → V`, `g (u, w) = (g u, g w)`. -/
@[instance_reducible]
def tangentNormalAction :
    MulAction G (TotalSpace (EA × NormalModelSpace EA V)
      (TangentSpace IA (M := A) ×ᵇ EmbeddingNormalSpace f)) :=
  letI := normalFiberBundle f
  letI := normalBundleAction f hf
  whitneySumAction (isSmoothEquivariantVectorBundle_tangent I IA G A)
    (isSmoothEquivariantVectorBundle_normal I f hf)

omit [IA.Boundaryless] [SMulCommClass G ℝ V] in
/-- The Whitney sum of the tangent bundle and the normal bundle is a differentiable `G`-vector
bundle. -/
theorem isSmoothEquivariantVectorBundle_tangentNormal :
    letI := normalFiberBundle f
    letI := tangentNormalAction I f hf
    IsSmoothEquivariantVectorBundle I IA (EA × NormalModelSpace EA V)
      (TangentSpace IA (M := A) ×ᵇ EmbeddingNormalSpace f) G := by
  let _ := normalFiberBundle f
  let _ := normalBundleAction f hf
  exact isSmoothEquivariantVectorBundle_whitneySum
    (isSmoothEquivariantVectorBundle_tangent I IA G A)
    (isSmoothEquivariantVectorBundle_normal I f hf)

/-- **The normal bundle is inverse to the tangent bundle** (T. tom Dieck, *Transformation Groups*,
p. 69). Let the compact Lie group `G` act smoothly on the manifold `A`, let `V` be a
finite-dimensional real representation of `G`, and let `f : A → V` be an equivariant smooth
embedding with normal bundle `ν`. There is an equivariant diffeomorphism `Φ : TA ⊕ ν ≅ A × V` over
`A` which is linear on the fibres, so `ν` is inverse to `TA`. On the summand `TA` it is the
differential of `f`, and the second component of `Φ(x, (0, w))` is a representative of the normal
class `w`. -/
theorem exists_tangent_whitneySum_normal [CompactSpace G] :
    letI := normalFiberBundle f
    letI := tangentNormalAction I f hf
    ∃ (Φ : TotalSpace (EA × NormalModelSpace EA V)
        (TangentSpace IA (M := A) ×ᵇ EmbeddingNormalSpace f)
        ≃ₘ^∞⟮IA.prod 𝓘(ℝ, EA × NormalModelSpace EA V), IA.prod 𝓘(ℝ, V)⟯ A × V)
      (L : ∀ x : A, (TangentSpace IA x × EmbeddingNormalSpace f x) ≃ₗ[ℝ] V),
      (∀ p, Φ p = (p.proj, L p.proj p.2)) ∧
      (∀ (g : G) (p), Φ (g • p) = (g • (Φ p).1, g • (Φ p).2)) ∧
      (∀ (x : A) (u : TangentSpace IA x), L x (u, 0) = mfderiv IA 𝓘(ℝ, V) f x u) ∧
      ∀ (x : A) (w : EmbeddingNormalSpace f x), f.normalClass x (by simp) (L x (0, w)) = w := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hc : ContinuousSMul G V := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) ∞
  obtain ⟨m, σ, e, -, he⟩ := exists_orthogonalOp_of_continuousSMul G V
  let _ := normalFiberBundle f
  let _ := normalBundleAction f hf
  let _ := tangentNormalAction I f hf
  refine ⟨tangentNormalDiffeomorph f e, tangentNormalEquiv f e,
    tangentNormalDiffeomorph_apply f e, fun g p ↦ ?_, fun x u ↦ ?_, fun x w ↦ ?_⟩
  · rw [tangentNormalDiffeomorph_apply, tangentNormalDiffeomorph_apply]
    refine Prod.ext rfl ?_
    refine Eq.trans ?_ (smul_add g _ _).symm
    have h1 := whitneySumAction_fst (isSmoothEquivariantVectorBundle_tangent I IA G A)
      (isSmoothEquivariantVectorBundle_normal I f hf) g p
    have h2 := whitneySumAction_snd (isSmoothEquivariantVectorBundle_tangent I IA G A)
      (isSmoothEquivariantVectorBundle_normal I f hf) g p
    refine congrArg₂ (· + ·) ?_ ?_
    · exact (congrArg (fun q : TangentBundle IA A ↦ embeddingDifferential f q.proj q.2) h1).trans
        (embeddingDifferential_smul hf g ⟨p.proj, p.2.1⟩)
    · exact (congrArg (fun q : EmbeddingNormalBundle f ↦ normalLift f e q.proj q.2) h2).trans
        (normalLift_smul hf he g ⟨p.proj, p.2.2⟩)
  · exact (congrArg (embeddingDifferential f x u + ·) (map_zero (normalLift f e x))).trans
      (add_zero _)
  · refine Eq.trans (congrArg (f.normalClass x (by simp)) ?_) (normalClass_normalLift f e x w)
    exact (congrArg (· + normalLift f e x w) (map_zero (embeddingDifferential f x))).trans
      (zero_add _)

end Equivariant

end TopComb
