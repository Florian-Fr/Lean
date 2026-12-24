module

public import TopComb.TransformationGroups.SmoothActions.NormalStrata
public import TopComb.TransformationGroups.SmoothNormalBundles.OrbitNormalBundle

/-!
# The normal bundle of the points of one orbit type

Let the compact Lie group `G` act smoothly on `M` and let `H` be a subgroup of `G`. The set
`M_(H)` of the points whose isotropy group is conjugate to `H` is an invariant submanifold of `M`.
This file describes its equivariant normal bundle `ν(M_(H), M)` (T. tom Dieck, *Transformation
Groups*, p. 71).

* `mem_subsetTangentSpace_pointsOfType_iff`: `v ∈ T_x M` is tangent to `M_(H)` exactly when its
  class in the slice representation `S_x = T_x M / T_x(Gx)` is fixed by `G_x`;
* `stratumNormalBundle I IM M H`: the normal bundle `ν(M_(H), M)`, a `G`-vector bundle;
* `stratumNormalFibreEquiv`: its fibre at `x` is the normal representation `V_x` of `G_x`;
* `isConjugatePair_stratumNormalFibre_iff`: so the partition of `M_(H)` into the sets `M_α`
  corresponds to the types of the fibres;
* `isOpenEmbedding_submanifoldNormalMap`: an injective equivariant local diffeomorphism `φ` with
  `A = φ⁻¹(B)` induces an open embedding `ν(A, M) → ν(B, N)`;
* `IsSmoothTube.exists_stratumNormalMap`: in a smooth tube `G ×_{G_x} S → M` the bundle
  `ν(M_(H), M)` is the normal bundle of `G ×_{G_x} S^{G_x}` in `G ×_{G_x} S`.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology MulAction Function Manifold Module Filter TauCeti

open scoped ContDiff Manifold

namespace TopComb

open LinearBundle TwistedProduct EquivariantVectorBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### Preimages of submanifolds and open embeddings of normal bundles -/

section Maps

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- The preimage of a submanifold under a local diffeomorphism is a submanifold. -/
theorem IsSmoothSubmanifold.preimage_of_isLocalDiffeomorph {B : Set N}
    (hB : IsSmoothSubmanifold IN B) {g : M → N} (hg : IsLocalDiffeomorph IM IN ∞ g) :
    IsSmoothSubmanifold IM (g ⁻¹' B) := by
  intro x hx
  obtain ⟨d, f, L, hf, hL, hfB⟩ := hB (g x) hx
  let e : EM ≃L[ℝ] EN := (hg x).mfderivToContinuousLinearEquiv (by simp)
  refine ⟨d, e.symm ∘ f ∘ g, L.map e.symm.toLinearEquiv.toLinearMap,
    (hg x).comp (hg := hf.comp (hg := e.symm.toDiffeomorph.isLocalDiffeomorph _)), ?_, ?_⟩
  · rw [← hL]
    exact (e.symm.toLinearEquiv.submoduleMap L).finrank_eq.symm
  · filter_upwards [((hg x).mdifferentiableAt (by simp)).continuousAt.eventually hfB] with z hz
    refine hz.trans ((Submodule.mem_map_equiv (e := e.symm.toLinearEquiv) (p := L)
      (x := e.symm (f (g z)))).trans ?_).symm
    exact iff_of_eq (congrArg (· ∈ L) (e.apply_symm_apply _))

/-- The tangent map of a local diffeomorphism is an open map. -/
theorem isOpenMap_tangentMap [IsManifold IM ∞ M] [IsManifold IN ∞ N] {g : M → N}
    (hg : IsLocalDiffeomorph IM IN ∞ g) : IsOpenMap (tangentMap IM IN g) := by
  refine IsOpenMap.of_nhds_le fun p ↦ ?_
  have hx := hg p.proj
  have hinv := hx.localInverse_isLocalDiffeomorphAt
  have hgx : hx.localInverse (g p.proj) = p.proj :=
    hx.localInverse_left_inv hx.localInverse_mem_target
  set ψ := hx.localInverse
  have hS : ContinuousAt (tangentMap IN IM ψ) (tangentMap IM IN g p) :=
    hinv.contMDiffAt.continuousAt_tangentMap (by simp)
  have hSp : tangentMap IN IM ψ (tangentMap IM IN g p) = p := by
    refine (tangentMap_comp_at p (hinv.mdifferentiableAt (by simp))
      (hx.mdifferentiableAt (by simp))).symm.trans ?_
    have h1 : (mfderiv IM IM (ψ ∘ g) p.proj : EM →L[ℝ] EM) = mfderiv IM IM id p.proj :=
      hx.localInverse_eventuallyEq_left.mfderiv_eq
    have h2 : (mfderiv IM IM (ψ ∘ g) p.proj p.2 : EM) = p.2 :=
      (congrArg (fun T : EM →L[ℝ] EM ↦ T p.2) h1).trans
        (congrArg (fun T : EM →L[ℝ] EM ↦ T p.2) (mfderiv_id (I := IM) (x := p.proj)))
    have key : ∀ (y : M) (w : EM), y = p.proj → w = p.2 → (⟨y, w⟩ : TangentBundle IM M) = p := by
      rintro y w rfl rfl
      rfl
    exact key _ _ hgx h2
  have hev : ∀ᶠ q in 𝓝 (tangentMap IM IN g p),
      tangentMap IM IN g (tangentMap IN IM ψ q) = q := by
    have h1 : ∀ᶠ y in 𝓝 (g p.proj), g ∘ ψ =ᶠ[𝓝 y] id ∧
        MDifferentiableAt IN IM ψ y ∧ MDifferentiableAt IM IN g (ψ y) := by
      filter_upwards [hx.localInverse_eventuallyEq_right.eventually_nhds, hinv.eventually] with y h1
        h2 using ⟨h1, h2.mdifferentiableAt (by simp), (hg _).mdifferentiableAt (by simp)⟩
    have h2 : Tendsto (TotalSpace.proj : TangentBundle IN N → N) (𝓝 (tangentMap IM IN g p))
        (𝓝 (g p.proj)) := (FiberBundle.continuous_proj EN (TangentSpace IN)).tendsto _
    filter_upwards [h2.eventually h1] with q hq
    obtain ⟨h3, h4, h5⟩ := hq
    refine (tangentMap_comp_at q h5 h4).symm.trans ?_
    have h6 : (mfderiv IN IN (g ∘ ψ) q.proj : EN →L[ℝ] EN) = mfderiv IN IN id q.proj :=
      h3.mfderiv_eq
    have h7 : (mfderiv IN IN (g ∘ ψ) q.proj q.2 : EN) = q.2 :=
      (congrArg (fun T : EN →L[ℝ] EN ↦ T q.2) h6).trans
        (congrArg (fun T : EN →L[ℝ] EN ↦ T q.2) (mfderiv_id (I := IN) (x := q.proj)))
    have key : ∀ (y : N) (w : EN), y = q.proj → w = q.2 → (⟨y, w⟩ : TangentBundle IN N) = q := by
      rintro y w rfl rfl
      rfl
    exact key _ _ h3.self_of_nhds h7
  have h1 : Tendsto (tangentMap IN IM ψ) (𝓝 (tangentMap IM IN g p)) (𝓝 p) := by
    have := hS.tendsto
    rwa [hSp] at this
  calc 𝓝 (tangentMap IM IN g p) =
        map (tangentMap IM IN g ∘ tangentMap IN IM ψ) (𝓝 (tangentMap IM IN g p)) := by
        conv_lhs => rw [← map_id (f := 𝓝 (tangentMap IM IN g p))]
        exact map_congr (hev.mono fun _ h ↦ h.symm)
    _ = map (tangentMap IM IN g) (map (tangentMap IN IM ψ) (𝓝 (tangentMap IM IN g p))) :=
        map_map.symm
    _ ≤ map (tangentMap IM IN g) (𝓝 p) := map_mono h1

/-- Let `g : M → N` be an injective local diffeomorphism and `B` a submanifold of `N`. The
differential of `g` induces an open embedding of `ν(g⁻¹(B), M)` into `ν(B, N)`. -/
theorem isOpenEmbedding_submanifoldNormalMap [IsManifold IM ∞ M] [IsManifold IN ∞ N]
    [FiniteDimensional ℝ EN] {A : Set M} {B : Set N} (hB : IsSmoothSubmanifold IN B) {g : M → N}
    (hg : IsLocalDiffeomorph IM IN ∞ g) (hinj : Injective g) (hAB : ∀ x, x ∈ A ↔ g x ∈ B) :
    letI := normalTopology IM A
    letI := normalTopology IN B
    IsOpenEmbedding (submanifoldNormalMap (hg.contMDiff.mdifferentiable (by simp))
      fun x hx ↦ (hAB x).1 hx : LinearBundle.Total (fun y : A ↦ SubmanifoldNormalSpace IM A y) →
        LinearBundle.Total (fun y : B ↦ SubmanifoldNormalSpace IN B y)) := by
  let _ := normalTopology IM A
  let _ := normalTopology IN B
  have hc := continuous_submanifoldNormalMap (fun x hx ↦ (hAB x).1 hx) hg.contMDiff
  refine .of_continuous_injective_isOpenMap hc ?_ ?_
  · rintro ⟨x, n⟩ ⟨y, n'⟩ h
    have h1 : g x = g y := congrArg (fun e ↦ (e.proj : N)) h
    obtain rfl : x = y := Subtype.ext (hinj h1)
    obtain ⟨L, hL⟩ := linearEquivAt_submanifoldNormalMap
      (hg.contMDiff.mdifferentiable (by simp)) (fun x hx ↦ (hAB x).1 hx) x (hg x) (.of_forall hAB)
    have h2 : L n = L n' := by
      have h3 := (hL n).symm.trans (h.trans (hL n'))
      exact TotalSpace.mk_injective (F := Unit) (⟨g x, (hAB x).1 x.2⟩ : B) h3
    rw [L.injective h2]
  · have hq : Continuous (normalClass IM A) := continuous_coinduced_rng
    let T : {p : TangentBundle IM M // p.proj ∈ A} → {p : TangentBundle IN N // p.proj ∈ B} :=
      fun p ↦ ⟨tangentMap IM IN g p.1, (hAB _).1 p.2⟩
    have hT : IsOpenMap T := by
      intro U hU
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
      refine isOpen_induced_iff.2 ⟨_, isOpenMap_tangentMap hg V hV, ?_⟩
      ext q
      constructor
      · rintro ⟨p, hp, hpq⟩
        have hpA : p.proj ∈ A := (hAB _).2 (by
          have : g p.proj = q.1.proj := congrArg TotalSpace.proj hpq
          rw [this]
          exact q.2)
        exact ⟨⟨p, hpA⟩, hp, Subtype.ext hpq⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.1, hp, rfl⟩
    exact IsOpenMap.of_comp hq (normalClass_surjective A)
      ((isOpenQuotientMap_normalClass hB).isOpenMap.comp hT)

end Maps

/-! ### The normal bundle of `M_(H)` -/

section Stratum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

/-- The composite `T_x M → S_x → V_x` of the projections onto the slice representation
`S_x = T_x M / T_x(Gx)` and onto the normal representation `V_x = S_x / S_x^{G_x}`. -/
def mkNormalRepresentation (x : M) : TangentSpace IM x →ₗ[ℝ] NormalRepresentation I IM G x :=
  (mkNormalQuotient (stabilizer G x) (OrbitNormalSpace I IM G x)).comp
    (mkOrbitNormal I IM G x).toLinearMap

/-- **The tangent space of `M_(H)`.** A tangent vector `v ∈ T_x M` is tangent to the submanifold of
the points of the orbit type of `x` exactly when its class in the slice representation
`S_x = T_x M / T_x(Gx)` is fixed by the isotropy group `G_x`. -/
theorem mem_subsetTangentSpace_pointsOfType_stabilizer_iff (x : M) (v : TangentSpace IM x) :
    v ∈ subsetTangentSpace IM (pointsOfType G (stabilizer G x)) x ↔
      mkOrbitNormal I IM G x v ∈ fixedVectorSubspace (stabilizer G x) (OrbitNormalSpace I IM G x) :=
    by
  have : FiniteDimensional ℝ (TangentSpace IM x) := inferInstanceAs (FiniteDimensional ℝ EM)
  obtain ⟨m, ρ, hρ, φ, hφ, h0⟩ := exists_isSmoothTube I IM (G := G) x
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  have : ContinuousSMul (stabilizer G x) (EuclideanSpace ℝ (Fin m)) :=
    continuousSMul_orthogonalMulAction ρ hρ
  obtain ⟨e, he, heq⟩ := hφ.exists_equiv_orbitNormalSpace h0
  let S := fixedVectorSubspace (stabilizer G x) (EuclideanSpace ℝ (Fin m))
  let F := fixedVectorSubspace (stabilizer G x) (OrbitNormalSpace I IM G x)
  have hSF : ∀ w, w ∈ S ↔ e w ∈ F := fun w ↦
    ⟨fun hw h ↦ by rw [← heq, hw h], fun hw h ↦ e.injective (by rw [heq, hw h])⟩
  let T : Submodule ℝ (TangentSpace IM x) := F.comap (mkOrbitNormal I IM G x).toLinearMap
  have hle : T ≤ subsetTangentSpace IM (pointsOfType G (stabilizer G x)) x := by
    intro v hv
    have hx : x ∈ pointsOfType G (stabilizer G x) := mem_pointsOfType_stabilizer x
    -- The orbit of `x` is contained in the set of the points of the orbit type of `x`.
    have horb : subsetTangentSpace IM (orbit G x) x ≤
        subsetTangentSpace IM (pointsOfType G (stabilizer G x)) x := by
      refine Submodule.span_mono ?_
      rintro v ⟨γ, h1, h2, h3, h4⟩
      refine ⟨γ, h1, h2.mono fun t ht ↦ ?_, h3, h4⟩
      obtain ⟨g, hg⟩ := ht
      rw [← hg]
      exact (pointsOfTypeSubMulAction G (stabilizer G x)).smul_mem g hx
    let w := e.symm (mkOrbitNormal I IM G x v)
    have hew : e w = mkOrbitNormal I IM G x v := e.apply_symm_apply _
    have hw : w ∈ S := (hSF w).2 (by rw [hew]; exact hv)
    have hd : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) IM (fun v ↦ φ (TwistedProduct.mk 1 v)) 0 w :
        EM) ∈ (subsetTangentSpace IM (pointsOfType G (stabilizer G x)) x : Submodule ℝ EM) := by
      have h1 := mfderiv_mem_subsetTangentSpace
        (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (IN := IM)
        (A := (S : Set (EuclideanSpace ℝ (Fin m))))
        (B := pointsOfType G (stabilizer G x)) (x := (0 : EuclideanSpace ℝ (Fin m)))
        (g := fun v ↦ φ (TwistedProduct.mk 1 v))
        (hφ.contMDiff_mk_one.mdifferentiable (by simp) 0)
        (.of_forall fun z hz ↦ (hφ.apply_mk_mem_pointsOfType_iff 1 z).2 hz) (v := w)
        ((SetLike.ext_iff.1 (subsetTangentSpace_submodule S S.zero_mem) w).2 hw)
      have h2 : ∀ y : M, y = x → ∀ u : EM,
          u ∈ (subsetTangentSpace IM (pointsOfType G (stabilizer G x)) y : Submodule ℝ EM) →
            u ∈ (subsetTangentSpace IM (pointsOfType G (stabilizer G x)) x : Submodule ℝ EM) := by
        rintro y rfl u hu
        exact hu
      exact h2 _ h0 _ h1
    have hdiff := (mkOrbitNormal_eq_iff I IM G).1 (hew.symm.trans (he w))
    rw [← subsetTangentSpace_orbit I IM x] at hdiff
    have h3 := Submodule.add_mem _ (horb hdiff) hd
    exact (sub_add_cancel (v : EM) _) ▸ h3
  suffices h : T = subsetTangentSpace IM (pointsOfType G (stabilizer G x)) x by
    rw [← h]
    rfl
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [(hφ.isSubmanifoldAt_pointsOfType h0).finrank_subsetTangentSpace
    (mem_pointsOfType_stabilizer x)]
  -- The kernel of `T_x M → V_x` is `T`.
  have hker : (mkNormalRepresentation I IM (G := G) x).ker = T := by
    ext v
    exact mkNormalQuotient_eq_zero_iff
  have hsurj : Surjective (mkNormalRepresentation I IM (G := G) x) :=
    (mkNormalQuotient_surjective _ _).comp (mkOrbitNormal_surjective I IM G x)
  have h1 := LinearMap.finrank_range_add_finrank_ker (mkNormalRepresentation I IM (G := G) x)
  rw [hker, LinearMap.range_eq_top.2 hsurj, finrank_top] at h1
  have h2 := finrank_normalQuotient_add (stabilizer G x) (OrbitNormalSpace I IM G x)
  have h3 := finrank_orbitTangentSubspace_add_finrank_orbitNormalSpace I IM G x
  have h4 := finrank_quotientModelSpace_stabilizer I IM (G := G) x
  have h5 : finrank ℝ S = finrank ℝ F := by
    have h6 : S.map e.toLinearEquiv.toLinearMap = F := by
      ext u
      refine (Submodule.mem_map_equiv (e := e.toLinearEquiv) (p := S)).trans ((hSF _).trans ?_)
      exact iff_of_eq (congrArg (· ∈ F) (e.apply_symm_apply u))
    rw [← h6]
    exact (e.toLinearEquiv.submoduleMap S).finrank_eq
  change finrank ℝ (NormalQuotient (stabilizer G x) (OrbitNormalSpace I IM G x)) + _ =
    finrank ℝ EM at h1
  change finrank ℝ T = _ + finrank ℝ S
  change _ = finrank ℝ (orbitTangentSubspace I IM G x) at h4
  change _ + finrank ℝ F = _ at h2
  omega

/-- A tangent vector `v ∈ T_x M` at a point `x` of `M_(H)` is tangent to `M_(H)` exactly when its
class in the slice representation `S_x` is fixed by `G_x`. -/
theorem mem_subsetTangentSpace_pointsOfType_iff {H : Subgroup G} {x : M} (hx : x ∈ pointsOfType G H)
    (v : TangentSpace IM x) : v ∈ subsetTangentSpace IM (pointsOfType G H) x ↔
      mkOrbitNormal I IM G x v ∈
        fixedVectorSubspace (stabilizer G x) (OrbitNormalSpace I IM G x) := by
  rw [pointsOfType_eq_of_mem hx]
  exact mem_subsetTangentSpace_pointsOfType_stabilizer_iff I IM x v

variable (M) in
/-- **The equivariant normal bundle** `ν(M_(H), M)` of the submanifold `M_(H) ⊆ M` of the points
whose isotropy group is conjugate to `H` (T. tom Dieck, *Transformation Groups*, p. 71). -/
def stratumNormalBundle (H : Subgroup G) :
    EquivariantVectorBundle ℝ G (pointsOfTypeSubMulAction G H : SubMulAction G M) :=
  equivariantNormalBundle I (A := pointsOfTypeSubMulAction G H)
    (isSmoothSubmanifold_pointsOfType I IM H)

/-- **The fibres of `ν(M_(H), M)`** (T. tom Dieck, *Transformation Groups*, p. 71). The fibre at
`x ∈ M_(H)` is the normal representation `V_x = S_x / S_x^{G_x}`: the class of `v ∈ T_x M` modulo
`T_x M_(H)` corresponds to the class of `v` in `V_x`. -/
def stratumNormalFibreEquiv {H : Subgroup G}
    (x : (pointsOfTypeSubMulAction G H : SubMulAction G M)) :
    (stratumNormalBundle I IM M H).Fiber x ≃ₗ[ℝ] NormalRepresentation I IM G (x : M) :=
  (Submodule.quotEquivOfEq _ _ (by
    ext v
    exact (mem_subsetTangentSpace_pointsOfType_iff I IM x.2 v).trans
      mkNormalQuotient_eq_zero_iff.symm)).trans
    ((mkNormalRepresentation I IM (G := G) (x : M)).quotKerEquivOfSurjective
      ((mkNormalQuotient_surjective _ _).comp (mkOrbitNormal_surjective I IM G (x : M))))

/-- The identification of the fibre with `V_x` sends classes to classes. -/
theorem stratumNormalFibreEquiv_mk {H : Subgroup G}
    (x : (pointsOfTypeSubMulAction G H : SubMulAction G M)) (v : TangentSpace IM (x : M)) :
    stratumNormalFibreEquiv I IM x (Submodule.Quotient.mk v) =
      mkNormalRepresentation I IM (G := G) (x : M) v :=
  rfl

/-- The identification of the fibre of `ν(M_(H), M)` at `x` with `V_x` is equivariant for the
isotropy group `G_x`. -/
theorem smul_stratumNormalFibreEquiv_symm {H : Subgroup G}
    (x : (pointsOfTypeSubMulAction G H : SubMulAction G M)) (h : stabilizer G (x : M))
    (u : NormalRepresentation I IM G (x : M)) :
    (h : G) • (⟨x, (stratumNormalFibreEquiv I IM x).symm u⟩ :
        (stratumNormalBundle I IM M H).Total) =
      ⟨x, (stratumNormalFibreEquiv I IM x).symm (h • u)⟩ := by
  obtain ⟨n, rfl⟩ := (stratumNormalFibreEquiv I IM x).surjective u
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ n
  have hh : (h : G) • (x : M) = x := h.2
  have h1 := isotropyTangentRepresentation_apply_eq_mfderiv I IM G (x : M) h v
  have h2 : h • stratumNormalFibreEquiv I IM x (Submodule.Quotient.mk v) =
      stratumNormalFibreEquiv I IM x (Submodule.Quotient.mk
        (isotropyTangentRepresentation I IM G (x : M) h v)) := by
    rw [stratumNormalFibreEquiv_mk, stratumNormalFibreEquiv_mk]
    exact (smul_mkNormalQuotient _ _ h _).trans
      (congrArg (mkNormalQuotient _ _) (smul_mkOrbitNormal I IM G (x : M) h v))
  have h3 : ∀ n, (stratumNormalFibreEquiv I IM x).symm (stratumNormalFibreEquiv I IM x n) = n :=
    (stratumNormalFibreEquiv I IM x).symm_apply_apply
  refine (congrArg (fun n ↦ (h : G) • (⟨x, n⟩ : (stratumNormalBundle I IM M H).Total))
    (h3 (Submodule.Quotient.mk v))).trans (Eq.trans ?_ (congrArg (fun n ↦
      (⟨x, n⟩ : (stratumNormalBundle I IM M H).Total)) ((congrArg _ h2).trans (h3 _))).symm)
  have key : ∀ (y : M) (hy : y ∈ (pointsOfTypeSubMulAction G H : SubMulAction G M)) (w : EM),
      y = x →
        normalClass IM ((pointsOfTypeSubMulAction G H : SubMulAction G M) : Set M) ⟨⟨y, w⟩, hy⟩ =
          normalClass IM ((pointsOfTypeSubMulAction G H : SubMulAction G M) : Set M)
            ⟨⟨(x : M), w⟩, x.2⟩ := by
    rintro y hy w rfl
    rfl
  refine Eq.trans ?_ (key ((h : G) • (x : M)) (SubMulAction.smul_mem _ _ x.2) _ hh)
  refine congrArg (normalClass IM ((pointsOfTypeSubMulAction G H : SubMulAction G M) : Set M))
    (a₁ := ⟨⟨(h : G) • (x : M), mfderiv IM IM (fun y : M ↦ (h : G) • y) (x : M) v⟩,
      SubMulAction.smul_mem _ _ x.2⟩) (Subtype.ext ?_)
  exact (congrArg (fun w : EM ↦ (⟨(h : G) • (x : M), w⟩ : TangentBundle IM M)) h1).symm

/-- The fibre of `ν(M_(H), M)` at `x`, as a representation of the isotropy group `G_x`. -/
abbrev StratumNormalFibre {H : Subgroup G}
    (x : (pointsOfTypeSubMulAction G H : SubMulAction G M)) : Type _ :=
  RepresentationSpace ((stratumNormalBundle I IM M H).fiberRep (stabilizer G (x : M)).subtype x
    fun h ↦ Subtype.ext h.2)

/-- The fibre of `ν(M_(H), M)` at `x` and the normal representation `V_x` are isomorphic
representations of `G_x`. -/
theorem exists_equiv_stratumNormalFibre {H : Subgroup G}
    (x : (pointsOfTypeSubMulAction G H : SubMulAction G M)) :
    ∃ e : StratumNormalFibre I IM x ≃ₗ[ℝ] NormalRepresentation I IM G (x : M),
      ∀ (h : stabilizer G (x : M)) (u : StratumNormalFibre I IM x), e (h • u) = h • e u := by
  refine ⟨(RepresentationSpace.equiv _).trans (stratumNormalFibreEquiv I IM x), fun h u ↦ ?_⟩
  refine ((stratumNormalFibreEquiv I IM x).symm_apply_eq.1
    (TotalSpace.mk_injective (F := Unit) x ?_)).symm
  refine (smul_stratumNormalFibreEquiv_symm I IM x h _).symm.trans ?_
  refine Eq.trans ?_ (mk_fiberRep _ _ x _ h (RepresentationSpace.equiv _ u)).symm
  exact congrArg (fun n ↦ (h : G) • (⟨x, n⟩ : (stratumNormalBundle I IM M H).Total))
    ((stratumNormalFibreEquiv I IM x).symm_apply_apply _)

/-- **The partition of `M_(H)` and the fibres of the normal bundle** (T. tom Dieck, *Transformation
Groups*, p. 71). A point `x ∈ M_(H)` belongs to the stratum `M_α` of the normal orbit type
`α = [H, V]` exactly when the pair of `G_x` and the fibre of `ν(M_(H), M)` at `x` is equivalent to
`(H, V)`. -/
theorem isConjugatePair_stratumNormalFibre_iff {H : Subgroup G} {V : Type*} [AddCommGroup V]
    [Module ℝ V] [DistribMulAction H V]
    (x : (pointsOfTypeSubMulAction G H : SubMulAction G M)) :
    IsConjugatePair H V (stabilizer G (x : M)) (StratumNormalFibre I IM x) ↔
      (x : M) ∈ (normalStratum I IM H V : SubMulAction G M) := by
  obtain ⟨e, he⟩ := exists_equiv_stratumNormalFibre I IM x
  have h := isConjugatePair_of_equiv e he
  exact ⟨fun h' ↦ h'.trans h, fun h' ↦ IsConjugatePair.trans h' h.symm⟩

variable {I IM}

/-- **The normal bundle of `M_(H)` in a tube** (T. tom Dieck, *Transformation Groups*, p. 71). Let
`φ : G ×_{G_x} S → M` be a smooth tube, for a representation `S` of `G_x`, and let `M_(H)` be the
set of the points of the orbit type of `x`. The preimage of `M_(H)` is `G ×_{G_x} S^{G_x}`, a
submanifold of `G ×_{G_x} S`, and the differential of `φ` defines an isomorphism of its normal
bundle with the part of `ν(M_(H), M)` over the image of `φ`: an equivariant open embedding of the
total spaces over `φ` that is a linear isomorphism on each fibre. -/
theorem IsSmoothTube.exists_stratumNormalMap {x : M} {hx : IsClosed (stabilizer G x : Set G)}
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [DistribMulAction (stabilizer G x) S] [SMulCommClass (stabilizer G x) ℝ S]
    [ContinuousSMul (stabilizer G x) S] {hS : IsSmoothSubgroupAction I 𝓘(ℝ, S) S hx}
    {φ : TwistedProduct (stabilizer G x) S → M} (hφ : IsSmoothTube I IM hS φ) :
    letI := smoothChartedSpace I hS
    haveI := isManifold_smooth I hS
    haveI := contMDiffSMul_smooth I hS
    ∃ A : SubMulAction G (TwistedProduct (stabilizer G x) S),
      (∀ g s, TwistedProduct.mk g s ∈ A ↔ s ∈ fixedVectorSubspace (stabilizer G x) S) ∧
      (∀ z, z ∈ A ↔ φ z ∈ pointsOfType G (stabilizer G x)) ∧
      ∃ (hA : IsSmoothSubmanifold 𝓘(ℝ, SmoothModelSpace I (stabilizer G x) S)
          (A : Set (TwistedProduct (stabilizer G x) S)))
        (Φ : (equivariantNormalBundle I hA).Total →
          (stratumNormalBundle I IM M (stabilizer G x)).Total),
        IsOpenEmbedding Φ ∧ (∀ (g : G) (e), Φ (g • e) = g • Φ e) ∧
          ∀ z : A, ∃ y : (pointsOfTypeSubMulAction G (stabilizer G x) : SubMulAction G M),
            (y : M) = φ z ∧ LinearEquivAt ℝ Φ z y := by
  let _ := smoothChartedSpace I hS
  have := isManifold_smooth I hS
  have := contMDiffSMul_smooth I hS
  have hB := isSmoothSubmanifold_pointsOfType I IM (M := M) (stabilizer G x)
  let A : SubMulAction G (TwistedProduct (stabilizer G x) S) :=
    { carrier := φ ⁻¹' pointsOfType G (stabilizer G x)
      smul_mem' := fun g z hz ↦ by
        change φ (g • z) ∈ pointsOfType G (stabilizer G x)
        rw [hφ.equivariant]
        exact (pointsOfTypeSubMulAction G (stabilizer G x)).smul_mem g hz }
  have hA : IsSmoothSubmanifold 𝓘(ℝ, SmoothModelSpace I (stabilizer G x) S)
      (A : Set (TwistedProduct (stabilizer G x) S)) :=
    hB.preimage_of_isLocalDiffeomorph hφ.isLocalDiffeomorph
  refine ⟨A, hφ.apply_mk_mem_pointsOfType_iff, fun _ ↦ Iff.rfl, hA,
    equivariantNormalMap I hA hB (hφ.contMDiff.mdifferentiable (by simp)) fun _ hz ↦ hz,
    isOpenEmbedding_submanifoldNormalMap hB hφ.isLocalDiffeomorph hφ.injective fun _ ↦ Iff.rfl,
    equivariantNormalMap_smul I hA hB _ _ hφ.equivariant, fun z ↦ ⟨⟨φ z, z.2⟩, rfl, ?_⟩⟩
  exact linearEquivAt_submanifoldNormalMap _ _ z (hφ.isLocalDiffeomorph z)
    (.of_forall fun _ ↦ Iff.rfl)

end Stratum

/-! ### Fibres as representations of one group -/

/-- **Equivalent pairs with the same group.** Two representations `V` and `W` of `H` define
equivalent pairs exactly when `W` is isomorphic to `V` after twisting by an element of the
normalizer of `H`: there are `n ∈ N(H)` and a linear isomorphism `L : V → W` with
`L(h v) = (n⁻¹ h n) L(v)`. -/
theorem isConjugatePair_same_group_iff {G : Type*} [Group G] {H : Subgroup G} {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [DistribMulAction H V] [AddCommGroup W] [Module ℝ W]
    [DistribMulAction H W] :
    IsConjugatePair H V H W ↔ ∃ (n : Subgroup.normalizer (H : Set G)) (L : V ≃ₗ[ℝ] W),
      ∀ (h : H) (v : V), L (h • v) =
        (⟨(n : G)⁻¹ * h * n, (Subgroup.mem_normalizer_iff''.1 n.2 h).1 h.2⟩ : H) • L v := by
  constructor
  · rintro ⟨a, ha, L, hL⟩
    exact ⟨⟨a, Subgroup.mem_normalizer_iff''.2 ha⟩, L, hL⟩
  · rintro ⟨n, L, hL⟩
    exact ⟨n, Subgroup.mem_normalizer_iff''.1 n.2, L, hL⟩

end TopComb
