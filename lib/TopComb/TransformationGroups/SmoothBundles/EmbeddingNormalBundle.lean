module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Map
public import TauCeti.Geometry.Manifold.Diffeomorph.Tangent
public import TopComb.TransformationGroups.SmoothBundles.HomogeneousBundle

/-!
# The normal bundle of an equivariant smooth embedding

Let the Lie group `G` act smoothly on the manifolds `A` and `M`, and let `f : A → M` be an
equivariant smooth embedding. The normal bundle of `f`, with the fibres `T_{f(x)} M / df(T_x A)`, is
a differentiable `G`-vector bundle over `A`: the element `g ∈ G` acts by the differentials of the
translation `y ↦ g y` of `M`.

* `NormalModelSpace EA EM`: the model fibre `ℝᶜ`, `c = dim M - dim A`;
* `normalFiberBundle f`, `contMDiffVectorBundle_normal`: the normal bundle as a smooth vector
  bundle;
* `normalBundleAction f hf`: the action of `G` on its total space;
* `isSmoothEquivariantVectorBundle_normal`: it is a differentiable `G`-vector bundle.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology Function Manifold Module MulAction Filter TauCeti

open scoped ContDiff Manifold

namespace TopComb

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  (f : SmoothEmbedding IA IM ∞ A M)

variable (EA EM) in
/-- The model fibre `ℝᶜ`, `c = dim M - dim A`, of the normal bundle of an embedding `A → M`. -/
abbrev NormalModelSpace : Type := EuclideanSpace ℝ (Fin (finrank ℝ EM - finrank ℝ EA))

/-- The normal space `T_{f(x)} M / df(T_x A)` of the smooth embedding `f : A → M` at `x`. -/
abbrev EmbeddingNormalSpace (x : A) : Type _ := f.NormalSpace x (by simp)

/-- The total space of the normal bundle of the smooth embedding `f : A → M`. -/
abbrev EmbeddingNormalBundle : Type _ :=
  TotalSpace (NormalModelSpace EA EM) (EmbeddingNormalSpace f)

/-- The normal bundle of a smooth embedding is a fibre bundle with fibre `ℝᶜ`. -/
@[instance_reducible]
def normalFiberBundle : FiberBundle (NormalModelSpace EA EM) (EmbeddingNormalSpace f) :=
  f.normalSpaceFiberBundle (by simp) finrank_euclideanSpace_fin

/-- The normal bundle of a smooth embedding is a vector bundle. -/
theorem vectorBundle_normal :
    letI := normalFiberBundle f
    VectorBundle ℝ (NormalModelSpace EA EM) (EmbeddingNormalSpace f) :=
  f.normalSpaceVectorBundle (by simp) finrank_euclideanSpace_fin

/-- The smooth manifolds are the manifolds of class `C^(∞ + 1)`, in the form used for bundles which
lose one derivative. -/
theorem isManifold_add_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [ChartedSpace H X] [h : IsManifold I ∞ X] : IsManifold I (∞ + 1) X :=
  h

/-- The normal bundle of a smooth embedding is a smooth vector bundle. -/
theorem contMDiffVectorBundle_normal :
    letI := normalFiberBundle f
    haveI := vectorBundle_normal f
    ContMDiffVectorBundle ∞ (NormalModelSpace EA EM) (EmbeddingNormalSpace f) IA :=
  haveI := isManifold_add_one IA A
  haveI := isManifold_add_one IM M
  f.normalSpaceContMDiffVectorBundle (m := ∞) (by simp) (by simp) finrank_euclideanSpace_fin

section Action

variable [MulAction G A] [MulAction G M] [ContMDiffConstSMul IM ∞ G M]
  (hf : ∀ (g : G) (x : A), f (g • x) = g • f x)

omit [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] [FiniteDimensional ℝ EM]
  [IsManifold IM ∞ M] [TopologicalSpace G] [ContMDiffConstSMul IM ∞ G M] in
include hf in
/-- An equivariant map commutes with the translations. -/
theorem smul_comp_embedding (g : G) : (fun y : M ↦ g • y) ∘ f = f ∘ fun x : A ↦ g • x :=
  funext fun x ↦ (hf g x).symm

/-- **The action on the normal bundle.** For an equivariant smooth embedding `f : A → M`, the
element `g ∈ G` maps the class of `v ∈ T_{f(x)} M` to the class of the image of `v` under the
differential of the translation `y ↦ g y`. -/
@[instance_reducible]
def normalBundleAction : MulAction G (EmbeddingNormalBundle f) where
  smul g := f.normalBundleMap f (by simp) (by simp) (smul_comp_embedding f hf g)
  one_smul p := by
    have h1 : (fun y : M ↦ (1 : G) • y) = id := funext fun y ↦ one_smul G y
    have h2 : (fun x : A ↦ (1 : G) • x) = id := funext fun y ↦ one_smul G y
    change f.normalBundleMap f (by simp) (by simp) (smul_comp_embedding f hf 1) p = p
    have key : ∀ (u : A → A) (v : M → M) (h : v ∘ f = f ∘ u), v = id → u = id →
        f.normalBundleMap (K := NormalModelSpace EA EM) (K' := NormalModelSpace EA EM) f
          (by simp) (by simp) h p = p := by
      rintro u v h rfl rfl
      exact congrFun (f.normalBundleMap_id (by simp)) p
    exact key _ _ _ h1 h2
  mul_smul g k p := by
    change f.normalBundleMap f (by simp) (by simp) (smul_comp_embedding f hf (g * k)) p = _
    have hd (g : G) : MDifferentiable IM IM (fun y : M ↦ g • y) :=
      ContMDiffConstSMul.mdifferentiable_const_smul (n := ∞) (by simp) g
    have key : ∀ (u : A → A) (v : M → M) (h : v ∘ f = f ∘ u),
        v = (fun y ↦ g • y) ∘ (fun y ↦ k • y) → u = (fun y ↦ g • y) ∘ (fun y ↦ k • y) →
        f.normalBundleMap (K := NormalModelSpace EA EM) (K' := NormalModelSpace EA EM) f
          (by simp) (by simp) h p =
          f.normalBundleMap f (by simp) (by simp) (smul_comp_embedding f hf g)
            (f.normalBundleMap (K' := NormalModelSpace EA EM) f (by simp) (by simp)
              (smul_comp_embedding f hf k) p) := by
      rintro u v h rfl rfl
      exact congrFun (f.normalBundleMap_comp f f (by simp) (by simp) (by simp) (hd k) (hd g)
        (smul_comp_embedding f hf k) (smul_comp_embedding f hf g)) p
    exact key _ _ _ (funext fun y ↦ mul_smul g k y) (funext fun y ↦ mul_smul g k y)

omit [TopologicalSpace G] [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] [FiniteDimensional ℝ EM]
  [IsManifold IM ∞ M] in
/-- On the fibres the action is given by the linear maps of the normal spaces which are induced by
the differentials of the translations. -/
theorem smul_eq_normalMap (g : G) (x : A) (u : EmbeddingNormalSpace f x) :
    letI := normalBundleAction f hf
    g • (⟨x, u⟩ : EmbeddingNormalBundle f) = ⟨g • x, f.normalMap f (by simp) (by simp)
      (u := fun x ↦ g • x) (v := fun y ↦ g • y)
        (EventuallyEq.of_eq (smul_comp_embedding f hf g)) u⟩ :=
  f.normalBundleMap_apply f (by simp) (by simp) (smul_comp_embedding f hf g) ⟨x, u⟩

omit [TopologicalSpace G] [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] [FiniteDimensional ℝ EM]
  [IsManifold IM ∞ M] in
/-- The action on normal classes: `g` maps the class of `v` to the class of `d(g ·)(v)`. -/
theorem smul_mk_normalClass (g : G) (x : A) (v : TangentSpace IM (f x)) :
    letI := normalBundleAction f hf
    g • (⟨x, f.normalClass x (by simp) v⟩ : EmbeddingNormalBundle f) =
      ⟨g • x, f.normalClass (g • x) (by simp) (tangentSpaceCast IM (g • f x) (f (g • x))
        (mfderiv IM IM (fun y : M ↦ g • y) (f x) v))⟩ :=
  (smul_eq_normalMap f hf g x _).trans <| congrArg (TotalSpace.mk (g • x))
    (f.normalMap_normalClass f (by simp) (by simp)
      (EventuallyEq.of_eq (smul_comp_embedding f hf g)) v)

variable [ContMDiffSMul IG IA ∞ G A] [ContMDiffSMul IG IM ∞ G M] [IsManifold IG ∞ G]

/-- The action of `G` on the pullback of the tangent bundle of `M` along an equivariant map. -/
private def pullbackSMul (p : G × TotalSpace EM ((f : A → M) *ᵖ (TangentSpace IM))) :
    TotalSpace EM ((f : A → M) *ᵖ (TangentSpace IM)) :=
  ⟨p.1 • p.2.proj, tangentSpaceCast IM (p.1 • f p.2.proj) (f (p.1 • p.2.proj))
    (mfderiv IM IM (fun y : M ↦ p.1 • y) (f p.2.proj) p.2.2)⟩

omit [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] [FiniteDimensional ℝ EM] in
include hf in
private theorem contMDiff_pullbackSMul :
    ContMDiff (IG.prod (IA.prod 𝓘(ℝ, EM))) (IA.prod 𝓘(ℝ, EM)) ∞ (pullbackSMul (G := G) f) := by
  have hlift : ContMDiff (IA.prod 𝓘(ℝ, EM)) (IM.prod 𝓘(ℝ, EM)) ∞
      (fun p : TotalSpace EM ((f : A → M) *ᵖ (TangentSpace IM)) ↦ Pullback.lift f p) :=
    ((Bundle.Pullback.contMDiff_iff f f.contMDiff).1 contMDiff_id).2
  refine (Bundle.Pullback.contMDiff_iff f f.contMDiff).2 ⟨?_, ?_⟩
  · exact contMDiff_fst.smul ((Bundle.contMDiff_proj _).comp contMDiff_snd)
  · have h1 : ContMDiff (IG.prod (IA.prod 𝓘(ℝ, EM))) (IM.prod 𝓘(ℝ, EM)) ∞
        fun p : G × TotalSpace EM ((f : A → M) *ᵖ (TangentSpace IM)) ↦
          p.1 • (Pullback.lift f p.2 : TangentBundle IM M) :=
      contMDiff_fst.smul (hlift.comp contMDiff_snd)
    refine h1.congr fun p ↦ ?_
    rw [TangentBundle.smul_eq_tangentMap]
    have key : ∀ (y y' : M) (w : EM), y = y' →
        (⟨y, w⟩ : TangentBundle IM M) = ⟨y', w⟩ := by
      rintro y y' w rfl
      rfl
    exact key _ _ _ (hf _ _)

/-- **The normal bundle of an equivariant smooth embedding is a differentiable `G`-vector bundle.**
-/
theorem isSmoothEquivariantVectorBundle_normal :
    letI := normalFiberBundle f
    letI := normalBundleAction f hf
    IsSmoothEquivariantVectorBundle IG IA (NormalModelSpace EA EM) (EmbeddingNormalSpace f) G := by
  let _ := normalFiberBundle f
  let _ := normalBundleAction f hf
  have := isManifold_add_one IA A
  have := isManifold_add_one IM M
  refine ⟨⟨fun p ↦ ?_⟩, fun g x ↦ ⟨(f.normalMap f (by simp) (by simp)
    (EventuallyEq.of_eq (smul_comp_embedding f hf g))).toLinearMap, smul_eq_normalMap f hf g x⟩⟩
  obtain ⟨U, hU, hpU, s, hs, hsU⟩ := f.exists_contMDiffOn_normalQuotientMap_rightInverse
    (P := NormalModelSpace EA EM) (m := ∞) (by simp) (by simp) finrank_euclideanSpace_fin p.2
  have h1 := f.contMDiff_normalQuotientMap (P := NormalModelSpace EA EM) (m := ∞) (by simp)
    (by simp) finrank_euclideanSpace_fin
  have h2 : ContMDiffAt (IG.prod (IA.prod 𝓘(ℝ, NormalModelSpace EA EM)))
      (IG.prod (IA.prod 𝓘(ℝ, EM))) ∞
      (fun q : G × EmbeddingNormalBundle f ↦ (q.1, s q.2)) p :=
    contMDiffAt_fst.prodMk ((hs.contMDiffAt (hU.mem_nhds hpU)).comp p contMDiffAt_snd)
  have h3 := (h1.comp (contMDiff_pullbackSMul IG f hf)).contMDiffAt.comp p h2
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hU.mem_nhds hpU)] with q hq
  have h4 : f.normalQuotientMap (by simp) (s q.2) = q.2 := hsU hq
  conv_lhs => rw [← h4]
  rw [f.normalQuotientMap_apply]
  refine (smul_mk_normalClass f hf q.1 (s q.2).proj (s q.2).2).trans ?_
  exact (f.normalQuotientMap_apply (by simp) (pullbackSMul f (q.1, s q.2))).symm

end Action

end TopComb
