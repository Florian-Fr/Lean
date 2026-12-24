module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.VectorBundle
public import TopComb.TransformationGroups.VectorBundle.OfVectorBundle
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.GroupTheory.GroupAction.Hom
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.TubularNeighborhood.SmoothMap

/-!
# The normal bundle of a `G`-submanifold of an orthogonal representation

Let the Lie group `G` act linearly, continuously and by isometries on the finite-dimensional
Euclidean space `V`, and let `f : M → V` be an equivariant smooth embedding of a smooth `G`-manifold
`M`. The normal space `N_x` at `x ∈ M` is the orthogonal complement of the image of `df_x` in `V`,
`TauCeti.normalSubspace`, and `E = {(x, v) | v ∈ N_x} ⊆ M × V` is the total space of the normal
bundle, with the smooth structure of `TauCeti.normalFiberBundle`.

* `contMDiffSMul_of_continuousSMul`: linear continuous actions of Lie groups are smooth;
* `smul_mem_normalSubspace`: `g N_x = N_{g x}`;
* `normalBundleMulAction`: the action `g (x, v) = (g x, g v)` on `E`;
* `contMDiffSMul_normalBundle`: this action is smooth;
* `isSmoothEmbedding_normalBundle`: `E → M × V` is a smooth embedding;
* `embeddingNormalBundle`: `E → M` is a `G`-vector bundle;
* `exists_homeomorph_embeddingNormalBundle`: its total space is `E ⊆ M × V`.
-/

@[expose] public section

noncomputable section

open Set Topology Manifold Bundle Function Module TauCeti

open scoped ContDiff Manifold InnerProductSpace

namespace TopComb

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]

variable (G) in
include I in
/-- A linear continuous action of a Lie group on a finite-dimensional real vector space is
smooth. -/
theorem contMDiffSMul_of_continuousSMul : ContMDiffSMul I 𝓘(ℝ, V) ∞ G V := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let L : G →* (V →L[ℝ] V) :=
    { toFun := fun g ↦ ⟨DistribSMul.toLinearMap ℝ V g, continuous_const_smul g⟩
      map_one' := by ext v; exact one_smul G v
      map_mul' := fun g h ↦ by ext v; exact mul_smul g h v }
  have hL : Continuous L := continuous_clm_apply.2 fun v ↦ continuous_id.smul continuous_const
  let U : G →* (V →L[ℝ] V)ˣ := L.toHomUnits
  have hU : Continuous U := by
    refine Units.continuous_iff.2 ⟨hL, ?_⟩
    have : (fun h ↦ ((U h)⁻¹ : (V →L[ℝ] V)ˣ).val) = fun h : G ↦ L h⁻¹ := by
      funext h
      rw [← map_inv]
      rfl
    exact this ▸ hL.comp continuous_inv
  have hs : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ L :=
    Units.contMDiff_val.comp (Lie.contMDiff_of_continuous_monoidHom (I' := 𝓘(ℝ, V →L[ℝ] V)) U hU)
  exact ⟨(hs.comp contMDiff_fst).clm_apply contMDiff_snd⟩

end Linear

section Action

variable {G : Type*} [Group G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]

/-- A linear action by isometries preserves the inner product. -/
theorem inner_smul_smul_of_norm_smul (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) (g : G) (v w : V) :
    ⟪g • v, g • w⟫_ℝ = ⟪v, w⟫_ℝ :=
  (⟨DistribSMul.toLinearMap ℝ V g, hV g⟩ : V →ₗᵢ[ℝ] V).inner_map_map v w

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]
  {f : M →[G] V}

/-- **The normal spaces are permuted by `G`.** Let `f : M → V` be a differentiable equivariant map
into a Euclidean space with a linear isometric action. If `v` is orthogonal to the image of `df_x`,
then `g v` is orthogonal to the image of `df_{g x}`. -/
theorem smul_mem_normalSubspace [FiniteDimensional ℝ V]
    (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) (hM : ∀ g : G, MDifferentiable IM IM (g • · : M → M))
    (hf : MDifferentiable IM 𝓘(ℝ, V) f) (g : G) {x : M} {v : V}
    (hv : v ∈ normalSubspace IM f x) : g • v ∈ normalSubspace IM f (g • x) := by
  have key : ∀ y : M, v ∈ normalSubspace IM f (g⁻¹ • y) → g • v ∈ normalSubspace IM f y := by
    intro y hy
    rw [mem_normalSubspace_iff] at hy ⊢
    intro u
    let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap (DistribSMul.toLinearMap ℝ V g⁻¹)
    have h1 : (f ∘ (g⁻¹ • ·) : M → V) = L ∘ f := funext fun z ↦ map_smul f g⁻¹ z
    have h2 : (mfderiv IM 𝓘(ℝ, V) f (g⁻¹ • y) : EM →L[ℝ] V)
        ((mfderiv IM IM (g⁻¹ • · : M → M) y : EM →L[ℝ] EM) u) =
        L ((mfderiv IM 𝓘(ℝ, V) f y : EM →L[ℝ] V) u) := by
      refine (mfderiv_comp_apply y (hf (g⁻¹ • y)) (hM g⁻¹ y) u).symm.trans ?_
      refine (congrArg (fun k : M → V ↦ (mfderiv IM 𝓘(ℝ, V) k y : EM →L[ℝ] V) u) h1).trans ?_
      refine (mfderiv_comp_apply y L.mdifferentiableAt (hf y) u).trans ?_
      exact congrArg (fun T : V →L[ℝ] V ↦ T ((mfderiv IM 𝓘(ℝ, V) f y : EM →L[ℝ] V) u))
        L.mfderiv_eq
    have h3 := hy ((mfderiv IM IM (g⁻¹ • · : M → M) y : EM →L[ℝ] EM) u)
    have h4 := inner_smul_smul_of_norm_smul hV g⁻¹ (g • v)
      ((mfderiv IM 𝓘(ℝ, V) f y : EM →L[ℝ] V) u)
    rw [inv_smul_smul] at h4
    exact h4.symm.trans ((congrArg (fun w : V ↦ ⟪v, w⟫_ℝ) h2).symm.trans h3)
  exact key _ (by rwa [inv_smul_smul])

variable (F : Type*)

/-- **The action on the normal bundle.** For an equivariant map `f : M → V` as in
`smul_mem_normalSubspace` the group `G` acts on `E = {(x, v) | v ∈ N_x}` by
`g (x, v) = (g x, g v)`. -/
@[instance_reducible]
def normalBundleMulAction [FiniteDimensional ℝ V] (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖)
    (hM : ∀ g : G, MDifferentiable IM IM (g • · : M → M)) (hf : MDifferentiable IM 𝓘(ℝ, V) f) :
    MulAction G (TotalSpace F fun x ↦ normalSubspace IM f x) where
  smul g p := ⟨g • p.proj, ⟨g • (p.2 : V), smul_mem_normalSubspace hV hM hf g p.2.2⟩⟩
  one_smul p := (isEmbedding_totalSpace_normalSubspace (I := IM) (F := F) f).injective
    (Prod.ext (one_smul G p.proj) (one_smul G (p.2 : V)))
  mul_smul g h p := (isEmbedding_totalSpace_normalSubspace (I := IM) (F := F) f).injective
    (Prod.ext (mul_smul g h p.proj) (mul_smul g h (p.2 : V)))

end Action

section Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] in
/-- The differential of a smooth embedding is injective at every point. -/
theorem mfderiv_injective_of_isSmoothEmbedding {f : M → V}
    (hf : IsSmoothEmbedding IM 𝓘(ℝ, V) ∞ f) (x : M) : Injective (mfderiv IM 𝓘(ℝ, V) f x) :=
  hf.isImmersion.mfderiv_injective (by simp) x

/-- The normal bundle of a smooth embedding into a Euclidean space as a bundle with the typical
fibre `F`, a vector space of dimension `dim V - dim M`. -/
@[instance_reducible]
def embeddingNormalFiberBundle {f : M → V} (hf : IsSmoothEmbedding IM 𝓘(ℝ, V) ∞ f)
    (hF : finrank ℝ F = finrank ℝ V - finrank ℝ EM) :
    FiberBundle F (fun x ↦ normalSubspace IM f x) :=
  normalFiberBundle (hf.contMDiff.of_le (by simp)) (mfderiv_injective_of_isSmoothEmbedding hf) hF

/-- **The total space of the normal bundle is a submanifold.** For a smooth embedding `f : M → V`
the inclusion of `E = {(x, v) | v ∈ N_x}` into `M × V` is a smooth embedding. -/
theorem isSmoothEmbedding_normalBundle {f : M → V} (hf : IsSmoothEmbedding IM 𝓘(ℝ, V) ∞ f)
    (hF : finrank ℝ F = finrank ℝ V - finrank ℝ EM) :
    letI := embeddingNormalFiberBundle hf hF
    IsSmoothEmbedding (IM.prod 𝓘(ℝ, F)) (IM.prod 𝓘(ℝ, V)) ∞
      fun p : TotalSpace F (fun x ↦ normalSubspace IM f x) ↦ (p.proj, (p.2 : V)) := by
  let := embeddingNormalFiberBundle hf hF
  have himm := mfderiv_injective_of_isSmoothEmbedding hf
  have hf' : ContMDiff IM 𝓘(ℝ, V) (∞ + 1) f := by simpa using hf.contMDiff
  have : IsManifold IM (∞ + 1) M := by simpa using (inferInstance : IsManifold IM ∞ M)
  let := normalVectorBundle (hf.contMDiff.of_le (by simp)) himm hF
  have : ContMDiffVectorBundle ∞ F (fun x ↦ normalSubspace IM f x) IM :=
    normalContMDiffVectorBundle hf' himm hF
  have hj : ContMDiff (IM.prod 𝓘(ℝ, F)) (IM.prod 𝓘(ℝ, V)) ∞
      fun p : TotalSpace F (fun x ↦ normalSubspace IM f x) ↦ (p.proj, (p.2 : V)) :=
    ((contMDiff_normalBundle_iff hf' himm hF).1 contMDiff_id).elim ContMDiff.prodMk
  refine ⟨TauCeti.isImmersion_iff_forall_isImmersionAt.mpr fun p ↦ ?_,
    isEmbedding_totalSpace_normalSubspace f⟩
  -- The orthogonal projections onto the normal spaces give a smooth retraction.
  let R : M × V → TotalSpace F (fun x ↦ normalSubspace IM f x) := fun q ↦
    ⟨q.1, ⟨(normalSubspace IM f q.1).starProjection q.2, Submodule.starProjection_apply_mem _ _⟩⟩
  have hR : ContMDiff (IM.prod 𝓘(ℝ, V)) (IM.prod 𝓘(ℝ, F)) ∞ R :=
    (contMDiff_normalBundle_iff hf' himm hF).2 ⟨contMDiff_fst,
      ((contMDiff_normalSubspace_starProjection hf' himm).comp contMDiff_fst).clm_apply
        contMDiff_snd⟩
  refine hj.contMDiffOn.isImmersionAt_of_comp_eventuallyEq_id isOpen_univ (mem_univ p) (by simp)
    ((hR _).mdifferentiableAt (by simp)) (.of_forall fun q ↦ ?_)
  refine (isEmbedding_totalSpace_normalSubspace f).injective (Prod.ext rfl ?_)
  exact Submodule.starProjection_eq_self_iff.2 q.2.2

variable [LieGroup I ∞ G] [ContMDiffSMul I IM ∞ G M]

include I in
omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [LieGroup I ∞ G] in
/-- The translations of a smooth action are differentiable. -/
theorem mdifferentiable_smul_of_contMDiffSMul (g : G) : MDifferentiable IM IM (g • · : M → M) :=
  (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiable (by simp)

/-- The action `g (x, v) = (g x, g v)` on the normal bundle of an equivariant smooth embedding of a
smooth `G`-manifold into an orthogonal representation. -/
@[instance_reducible]
def embeddingNormalMulAction (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) {f : M →[G] V}
    (hf : IsSmoothEmbedding IM 𝓘(ℝ, V) ∞ f) (F : Type*) :
    MulAction G (TotalSpace F fun x ↦ normalSubspace IM f x) :=
  normalBundleMulAction F hV (mdifferentiable_smul_of_contMDiffSMul I)
    (hf.contMDiff.mdifferentiable (by simp))

/-- **The action on the normal bundle is smooth.** -/
theorem contMDiffSMul_normalBundle [FiniteDimensional ℝ E]
    (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) {f : M →[G] V}
    (hf : IsSmoothEmbedding IM 𝓘(ℝ, V) ∞ f) (hF : finrank ℝ F = finrank ℝ V - finrank ℝ EM) :
    letI := embeddingNormalFiberBundle hf hF
    letI := embeddingNormalMulAction I hV hf F
    ContMDiffSMul I (IM.prod 𝓘(ℝ, F)) ∞ G (TotalSpace F fun x ↦ normalSubspace IM f x) := by
  let := embeddingNormalFiberBundle hf hF
  let := embeddingNormalMulAction I hV hf F
  have himm := mfderiv_injective_of_isSmoothEmbedding hf
  have hf' : ContMDiff IM 𝓘(ℝ, V) (∞ + 1) f := by simpa using hf.contMDiff
  have : IsManifold IM (∞ + 1) M := by simpa using (inferInstance : IsManifold IM ∞ M)
  have : ContMDiffSMul I 𝓘(ℝ, V) ∞ G V := contMDiffSMul_of_continuousSMul I G V
  obtain ⟨h1, h2⟩ := (contMDiff_normalBundle_iff hf' himm hF).1
    (contMDiff_id (M := TotalSpace F fun x ↦ normalSubspace IM f x))
  refine ⟨(contMDiff_normalBundle_iff hf' himm hF).2 ⟨?_, ?_⟩⟩
  · exact (contMDiff_smul (I := I) (I' := IM) (n := ∞)).comp
      (contMDiff_fst.prodMk (h1.comp contMDiff_snd))
  · exact (contMDiff_smul (I := I) (I' := 𝓘(ℝ, V)) (n := ∞)).comp
      (contMDiff_fst.prodMk (h2.comp contMDiff_snd))

/-- **The normal bundle is a `G`-vector bundle.** The normal bundle `E → M`, `(x, v) ↦ x`, of an
equivariant smooth embedding of a smooth `G`-manifold into an orthogonal representation, with the
fibres `N_x` and the action `g (x, v) = (g x, g v)`. -/
def embeddingNormalBundle [FiniteDimensional ℝ E]
    (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) {f : M →[G] V}
    (hf : IsSmoothEmbedding IM 𝓘(ℝ, V) ∞ f) (hF : finrank ℝ F = finrank ℝ V - finrank ℝ EM) :
    EquivariantVectorBundle ℝ G M :=
  letI := embeddingNormalFiberBundle hf hF
  letI := embeddingNormalMulAction I hV hf F
  haveI := normalVectorBundle (hf.contMDiff.of_le (by simp))
    (mfderiv_injective_of_isSmoothEmbedding hf) hF
  haveI := contMDiffSMul_normalBundle I hV hf hF
  haveI : ContinuousSMul G (TotalSpace F fun x ↦ normalSubspace IM f x) :=
    ContMDiffSMul.continuousSMul (I := I) (I' := IM.prod 𝓘(ℝ, F)) ∞
  EquivariantVectorBundle.ofVectorBundle F (fun x ↦ normalSubspace IM f x) fun g x ↦
    ⟨(DistribSMul.toLinearMap ℝ V g).restrict fun _ hv ↦ smul_mem_normalSubspace hV
      (mdifferentiable_smul_of_contMDiffSMul I) (hf.contMDiff.mdifferentiable (by simp)) g hv,
      fun _ ↦ rfl⟩

/-- The total space of `embeddingNormalBundle` is equivariantly homeomorphic over `M` to the
subspace `{(x, v) | v ∈ N_x}` of `M × V`, linearly on every fibre. -/
theorem exists_homeomorph_embeddingNormalBundle [FiniteDimensional ℝ E]
    (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) {f : M →[G] V}
    (hf : IsSmoothEmbedding IM 𝓘(ℝ, V) ∞ f) (hF : finrank ℝ F = finrank ℝ V - finrank ℝ EM) :
    ∃ e : (embeddingNormalBundle I hV hf hF).Total ≃ₜ
        {p : M × V | p.2 ∈ normalSubspace IM f p.1},
      (∀ b, (e b).1.1 = b.proj) ∧ (∀ (g : G) b, (e (g • b)).1 = g • (e b).1) ∧
        ∀ x, IsLinearMap ℝ fun v : (embeddingNormalBundle I hV hf hF).Fiber x ↦ (e ⟨x, v⟩).1.2 := by
  let := embeddingNormalFiberBundle hf hF
  let := embeddingNormalMulAction I hV hf F
  have := normalVectorBundle (hf.contMDiff.of_le (by simp))
    (mfderiv_injective_of_isSmoothEmbedding hf) hF
  let j : TotalSpace F (fun x ↦ normalSubspace IM f x) ≃ₜ
      {p : M × V | p.2 ∈ normalSubspace IM f p.1} :=
    (isEmbedding_totalSpace_normalSubspace f).toHomeomorph.trans (.setCongr (by
      ext p
      exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ q.2.2, fun hp ↦ ⟨⟨p.1, ⟨p.2, hp⟩⟩, rfl⟩⟩))
  exact ⟨(TopVectorBundle.ofVectorBundleHomeomorph ℝ F fun x ↦ normalSubspace IM f x).trans j,
    fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

end Bundle

end TopComb
