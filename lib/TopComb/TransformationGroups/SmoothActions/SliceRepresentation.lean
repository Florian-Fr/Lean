module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import TopComb.TransformationGroups.SmoothActions.SliceTheorem

/-!
# The slice representation

Let a compact Lie group `G` act smoothly on `M`, let `x ∈ M`, and let `φ : G ×_{G_x} V → M` be a
smooth tube with `φ[e, 0] = x`, for a finite-dimensional representation `V` of `G_x`. The
differential of `v ↦ φ[e, v]` at `0`, followed by the projection onto `T_x M / T_x(G x)`, is an
isomorphism of representations of `G_x`. So `V` is determined by `M` and `x` up to isomorphism; it
is called the slice representation at `x` (T. tom Dieck, *Transformation Groups*, Theorem I.5.6,
p. 40, and p. 70).

* `IsSmoothTube.isLocalDiffeomorph_mk_one`: at a fixed point `x`, `v ↦ φ[e, v]` is a local
  diffeomorphism;
* `IsSmoothTube.exists_equiv_orbitNormalSpace`: `V` is isomorphic to `T_x M / T_x(G x)`;
* `IsSmoothTube.exists_equivariant_equiv`: `V` is unique up to isomorphism;
* `orbitTangentSubspace_eq_bot`, `IsSmoothTube.exists_equiv_tangentSpace`: at a fixed point the
  slice representation is the tangent representation on `T_x M`;
* `exists_linearization`: near a fixed point the action is equivalent to an orthogonal
  representation.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module TauCeti

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open TwistedProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ E HG} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]

namespace IsSmoothTube

section General

variable {H : Subgroup G} {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES]
  [FiniteDimensional ℝ ES]
  {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [IS.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S] [T2Space S]
  [MulAction H S] {hH : IsClosed (H : Set G)}
  {hS : IsSmoothSubgroupAction I IS S hH} {φ : TwistedProduct H S → M}

omit [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [ContMDiffSMul I IM ∞ G M] in
/-- The slice map `s ↦ φ[e, s]` of a smooth tube is smooth. -/
theorem contMDiff_mk_one (hφ : IsSmoothTube I IM hS φ) :
    ContMDiff IS IM ∞ (fun s ↦ φ (TwistedProduct.mk 1 s)) :=
  letI := smoothChartedSpace I hS
  hφ.contMDiff.comp ((contMDiff_mk' I hS).comp (contMDiff_const.prodMk contMDiff_id))

omit [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [ContMDiffSMul I IM ∞ G M] in
/-- For a smooth tube `φ`, the map `G × S → M`, `(g, s) ↦ g φ[e, s]`, is a submersion. -/
theorem surjective_mfderiv_smul (hφ : IsSmoothTube I IM hS φ) (p : G × S) :
    Surjective (mfderiv (I.prod IS) IM
      (fun p : G × S ↦ p.1 • φ (TwistedProduct.mk 1 p.2)) p) := by
  let _ := smoothChartedSpace I hS
  have := isManifold_smooth I hS
  have hcomp : (fun p : G × S ↦ p.1 • φ (TwistedProduct.mk 1 p.2)) =
      φ ∘ (mk' : G × S → TwistedProduct H S) := funext fun p ↦ (hφ.apply_mk p.1 p.2).symm
  intro w
  obtain ⟨u, hu⟩ := ((hφ.isLocalDiffeomorph (mk' p)).isInvertible_mfderiv (by simp)).surjective w
  obtain ⟨v, rfl⟩ := (isSubmersion_mk' I hS).surjective_mfderiv (by simp) p u
  refine ⟨v, ?_⟩
  rw [hcomp]
  exact (mfderiv_comp_apply p (hφ.contMDiff.mdifferentiable (by simp) _)
    ((contMDiff_mk' I hS).mdifferentiable (by simp) p) v).trans hu

omit [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [ContMDiffSMul I IM ∞ G M] in
/-- The dimension formula `dim M + dim H = dim G + dim S` for a smooth tube. -/
theorem finrank_add (hφ : IsSmoothTube I IM hS φ) (s : S) :
    finrank ℝ EM + finrank ℝ (SubgroupModelSpace I H) = finrank ℝ E + finrank ℝ ES := by
  let _ := smoothChartedSpace I hS
  have h1 : finrank ℝ (SmoothModelSpace I H ES) = finrank ℝ EM :=
    ((hφ.isLocalDiffeomorph (TwistedProduct.mk 1 s)).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv.finrank_eq
  rw [← h1]
  exact finrank_smoothModelSpace_add I hH

omit [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [ContMDiffSMul I IM ∞ G M] in
/-- If `H = G`, the slice map `s ↦ φ[e, s]` of a smooth tube `G ×_G S → M` is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_mk_one (hφ : IsSmoothTube I IM hS φ) (hG : ∀ g : G, g ∈ H) :
    IsLocalDiffeomorph IS IM ∞ (fun s ↦ φ (TwistedProduct.mk 1 s)) := by
  let _ := smoothChartedSpace I hS
  let _ := subgroupChartedSpace I hH
  have := lieGroup_subgroupChartedSpace I hH
  have : ContMDiffSMul 𝓘(ℝ, SubgroupModelSpace I H) IS ∞ H S := hS
  -- The inverse of `s ↦ [e, s]` is `[g, s] ↦ g s`.
  let c : G →* H := (MonoidHom.id G).codRestrict H hG
  have hc : ContMDiff I 𝓘(ℝ, SubgroupModelSpace I H) ∞ c :=
    Lie.contMDiff_of_continuous_monoidHom (I' := 𝓘(ℝ, SubgroupModelSpace I H)) c
      (continuous_id.subtype_mk _)
  let q : TwistedProduct H S → S := lift (fun g s ↦ c g • s) fun g h s ↦ by
    rw [map_mul, mul_smul]
    rfl
  have hqmk (g : G) (s : S) : q (TwistedProduct.mk g s) = c g • s := lift_mk _ _ g s
  let j : S ≃ₘ^∞⟮IS, 𝓘(ℝ, SmoothModelSpace I H ES)⟯ TwistedProduct H S :=
    { toFun := fun s ↦ TwistedProduct.mk 1 s
      invFun := q
      left_inv := fun s ↦ by rw [hqmk, map_one, one_smul]
      right_inv := ind fun g s ↦ by
        rw [hqmk]
        exact (mk_one_smul (c g) s).trans (mk_eq_smul_mk_one g s).symm
      contMDiff_toFun := (contMDiff_mk' I hS).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (contMDiff_iff_comp_mk' I hS).2 (by
        exact ((hc.comp contMDiff_fst).smul contMDiff_snd).congr fun p ↦ hqmk p.1 p.2) }
  exact fun s ↦ (j.isLocalDiffeomorph s).comp (hg := hφ.isLocalDiffeomorph (j s))

end General

variable {x : M} {hx : IsClosed (stabilizer G x : Set G)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction (stabilizer G x) V] [SMulCommClass (stabilizer G x) ℝ V]
  [ContinuousSMul (stabilizer G x) V] {hV : IsSmoothSubgroupAction I 𝓘(ℝ, V) V hx}
  {φ : TwistedProduct (stabilizer G x) V → M}

variable [IM.Boundaryless] [T2Space M]

/-- **The slice representation.** For a smooth tube `φ : G ×_{G_x} V → M` with `φ[e, 0] = x` and a
representation `V` of `G_x`, the differential of `v ↦ φ[e, v]` at `0`, followed by the projection
to `T_x M / T_x(G x)`, is an isomorphism `V ≅ T_x M / T_x(G x)` of representations of `G_x`. -/
theorem exists_equiv_orbitNormalSpace (hφ : IsSmoothTube I IM hV φ)
    (h0 : φ (TwistedProduct.mk 1 0) = x) :
    ∃ e : V ≃L[ℝ] OrbitNormalSpace I IM G x,
      (∀ v, e v = mkOrbitNormal I IM G x
        (mfderiv 𝓘(ℝ, V) IM (fun v ↦ φ (TwistedProduct.mk 1 v)) 0 v : EM)) ∧
      ∀ (h : stabilizer G x) (v : V), e (h • v) = h • e v := by
  set σ : V → M := fun v ↦ φ (TwistedProduct.mk 1 v)
  have hσ : ContMDiff 𝓘(ℝ, V) IM ∞ σ := hφ.contMDiff_mk_one
  have hσ0 : σ 0 = x := h0
  let D : V →L[ℝ] TangentSpace IM x := (mfderiv 𝓘(ℝ, V) IM σ 0 : V →L[ℝ] EM)
  let L : V →L[ℝ] OrbitNormalSpace I IM G x := (mkOrbitNormal I IM G x).comp D
  -- The normal space is spanned by the image of `D`, since `(g, v) ↦ g σ(v)` is a submersion.
  have hsurj : Surjective L := by
    intro n
    obtain ⟨u, rfl⟩ := mkOrbitNormal_surjective I IM G x n
    obtain ⟨p, hp⟩ := hφ.surjective_mfderiv_smul (1, 0) (show EM from u)
    have hF : ContMDiff (I.prod 𝓘(ℝ, V)) IM ∞ (fun p : G × V ↦ p.1 • σ p.2) :=
      contMDiff_fst.smul (hσ.comp contMDiff_snd)
    have hadd := (mfderiv_prod_eq_add_apply (v := p)
      (hF.mdifferentiable (by simp) (1, 0))).symm.trans hp
    have h1 : (mfderiv I IM (fun g : G ↦ g • σ 0) 1 p.1 : EM) =
        mfderiv I IM (fun g : G ↦ g • x) 1 p.1 :=
      congrArg (fun y ↦ (mfderiv I IM (fun g : G ↦ g • y) 1 p.1 : EM)) hσ0
    have h2 : (mfderiv 𝓘(ℝ, V) IM (fun v : V ↦ (1 : G) • σ v) 0 p.2 : EM) = D p.2 :=
      congrArg (fun f : V → M ↦ (mfderiv 𝓘(ℝ, V) IM f 0 p.2 : EM))
        (funext fun v ↦ one_smul G (σ v))
    have hsum : @HAdd.hAdd EM EM EM _ (mfderiv I IM (fun g : G ↦ g • x) 1 p.1) (D p.2) = u :=
      (congrArg₂ (fun a b : EM ↦ a + b) h1 h2).symm.trans hadd
    obtain ⟨ξ, hξ⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ _).1
      ((range_mfderiv_smul_const (I := I) (I' := IM) x (1 : G)).le ⟨p.1, rfl⟩)
    rw [InfinitesimalAction.fundamental_apply] at hξ
    have hξ' : (fundamentalVectorField IM ξ x : EM) =
        mfderiv I IM (fun g : G ↦ g • x) 1 p.1 :=
      (congrArg (fun y ↦ (fundamentalVectorField IM ξ y : EM)) (one_smul G x)).symm.trans hξ
    refine ⟨p.2, ((mkOrbitNormal_eq_iff I IM G).2 ?_).symm⟩
    refine (mem_orbitTangentSubspace_iff I IM G).2 ⟨ξ, ?_⟩
    exact hξ'.trans (eq_sub_of_add_eq hsum)
  have hdim : finrank ℝ V = finrank ℝ (OrbitNormalSpace I IM G x) := by
    have h1 := hφ.finrank_add 0
    have h2 := finrank_orbitTangentSubspace_add_finrank_orbitNormalSpace I IM G x
    have h3 := finrank_orbitTangent_add_finrank_stabilizer I IM (G := G) x
    change finrank ℝ (orbitTangentSubspace I IM G x) +
      finrank ℝ (SubgroupModelSpace I (stabilizer G x)) = _ at h3
    omega
  have hinj : Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) hdim).2 hsurj
  let e : V ≃L[ℝ] OrbitNormalSpace I IM G x :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  refine ⟨e, fun v ↦ rfl, fun h v ↦ ?_⟩
  change mkOrbitNormal I IM G x (D (h • v)) = h • mkOrbitNormal I IM G x (D v)
  rw [smul_mkOrbitNormal]
  -- Differentiate `σ(h v) = h σ(v)` at `0`.
  let A : V →L[ℝ] V := ⟨DistribSMul.toLinearMap ℝ V h, continuous_const_smul h⟩
  have hA : σ ∘ A = (fun y : M ↦ (h : G) • y) ∘ σ := funext fun v ↦ by
    change φ (TwistedProduct.mk 1 (h • v)) = (h : G) • φ (TwistedProduct.mk 1 v)
    rw [TwistedProduct.mk_one_smul, hφ.equivariant]
  have hsm : ContMDiff IM IM ∞ (fun y : M ↦ (h : G) • y) :=
    ContMDiffSMul.contMDiff_const_smul (I := I) (I' := IM) (n := ∞) (h : G)
  have h1 := mfderiv_comp_apply_of_eq (0 : V) (hσ.mdifferentiable (by simp) (0 : V))
    (A.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) 0) (map_zero A) v
  have h2 := mfderiv_comp_apply_of_eq (0 : V) (hsm.mdifferentiable (by simp) x)
    (hσ.mdifferentiable (by simp) 0) hσ0 v
  have h3 : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) A 0 v : V) = h • v := by
    rw [mfderiv_eq_fderiv, A.fderiv]
    rfl
  have h4 : (mfderiv 𝓘(ℝ, V) IM (σ ∘ A) 0 v : EM) =
      mfderiv 𝓘(ℝ, V) IM ((fun y : M ↦ (h : G) • y) ∘ σ) 0 v :=
    congrArg (fun f : V → M ↦ (mfderiv 𝓘(ℝ, V) IM f 0 v : EM)) hA
  refine congrArg _ ?_
  have h5 : (D (h • v) : EM) = mfderiv 𝓘(ℝ, V) IM (σ ∘ A) 0 v := by
    rw [← h3]
    exact h1.symm
  exact h5.trans (h4.trans (h2.trans
    (isotropyTangentRepresentation_apply_eq_mfderiv I IM G x h (D v)).symm))

/-- **Uniqueness of the slice representation** (T. tom Dieck, *Transformation Groups*, Theorem
I.5.6). If `φ : G ×_{G_x} V → M` and `ψ : G ×_{G_x} W → M` are smooth tubes with
`φ[e, 0] = x = ψ[e, 0]`, then the representations `V` and `W` of `G_x` are isomorphic. -/
theorem exists_equivariant_equiv (hφ : IsSmoothTube I IM hV φ)
    (h0 : φ (TwistedProduct.mk 1 0) = x)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [DistribMulAction (stabilizer G x) W] [SMulCommClass (stabilizer G x) ℝ W]
    [ContinuousSMul (stabilizer G x) W] {hW : IsSmoothSubgroupAction I 𝓘(ℝ, W) W hx}
    {ψ : TwistedProduct (stabilizer G x) W → M} (hψ : IsSmoothTube I IM hW ψ)
    (h0' : ψ (TwistedProduct.mk 1 0) = x) :
    ∃ e : V ≃L[ℝ] W, ∀ (h : stabilizer G x) (v : V), e (h • v) = h • e v := by
  obtain ⟨e, -, he⟩ := hφ.exists_equiv_orbitNormalSpace h0
  obtain ⟨f, -, hf⟩ := hψ.exists_equiv_orbitNormalSpace h0'
  refine ⟨e.trans f.symm, fun h v ↦ ?_⟩
  change f.symm (e (h • v)) = h • f.symm (e v)
  rw [he, f.symm_apply_eq, hf, f.apply_symm_apply]

end IsSmoothTube

/-! ### Fixed points -/

section Fixed

variable [IM.Boundaryless] [T2Space M] {x : M}

omit [I.Boundaryless] [T2Space G] [CompactSpace G] [IM.Boundaryless] [T2Space M] in
/-- The orbit tangent space at a fixed point is trivial. -/
theorem orbitTangentSubspace_eq_bot (hfix : ∀ g : G, g • x = x) :
    orbitTangentSubspace I IM G x = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
  obtain ⟨ξ, rfl⟩ := (mem_orbitTangentSubspace_iff I IM G).1 hv
  exact fundamentalVectorField_eq_zero_of_forall_smul_eq hfix ξ

namespace IsSmoothTube

variable {hx : IsClosed (stabilizer G x : Set G)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction (stabilizer G x) V] [SMulCommClass (stabilizer G x) ℝ V]
  [ContinuousSMul (stabilizer G x) V] {hV : IsSmoothSubgroupAction I 𝓘(ℝ, V) V hx}
  {φ : TwistedProduct (stabilizer G x) V → M}

/-- **The tangential representation.** At a fixed point `x` of `G`, the slice representation is the
representation of `G = G_x` on `T_x M` by differentials: for a smooth tube `φ : G ×_G V → M` with
`φ[e, 0] = x`, the differential of `v ↦ φ[e, v]` at `0` is an equivariant isomorphism
`V ≅ T_x M` (T. tom Dieck, *Transformation Groups*, p. 40, after Theorem I.5.6). -/
theorem exists_equiv_tangentSpace (hfix : ∀ g : G, g • x = x) (hφ : IsSmoothTube I IM hV φ)
    (h0 : φ (TwistedProduct.mk 1 0) = x) :
    ∃ e : V ≃L[ℝ] TangentSpace IM x,
      (∀ v, (e v : EM) = mfderiv 𝓘(ℝ, V) IM (fun v ↦ φ (TwistedProduct.mk 1 v)) 0 v) ∧
      ∀ (h : stabilizer G x) (v : V),
        e (h • v) = isotropyTangentRepresentation I IM G x h (e v) := by
  obtain ⟨f, hf, hequi⟩ := hφ.exists_equiv_orbitNormalSpace h0
  let D : V →L[ℝ] TangentSpace IM x :=
    (mfderiv 𝓘(ℝ, V) IM (fun v ↦ φ (TwistedProduct.mk 1 v)) 0 : V →L[ℝ] EM)
  have hfD (v : V) : f v = mkOrbitNormal I IM G x (D v) := hf v
  have hker (u w : TangentSpace IM x) (h : mkOrbitNormal I IM G x u = mkOrbitNormal I IM G x w) :
      u = w := by
    have h' := (mkOrbitNormal_eq_iff I IM G).1 h
    rw [orbitTangentSubspace_eq_bot hfix, Submodule.mem_bot] at h'
    exact sub_eq_zero.1 h'
  have hD : Bijective D := by
    refine ⟨fun v w h ↦ f.injective ?_, fun u ↦ ⟨f.symm (mkOrbitNormal I IM G x u), hker _ _ ?_⟩⟩
    · rw [hfD, hfD, h]
    · rw [← hfD, f.apply_symm_apply]
  have : FiniteDimensional ℝ (TangentSpace IM x) := inferInstanceAs (FiniteDimensional ℝ EM)
  refine ⟨(LinearEquiv.ofBijective D.toLinearMap hD).toContinuousLinearEquiv, fun v ↦ rfl,
    fun h v ↦ hker _ _ ?_⟩
  change mkOrbitNormal I IM G x (D (h • v)) = mkOrbitNormal I IM G x
    (isotropyTangentRepresentation I IM G x h (D v))
  rw [← hfD, hequi, hfD, smul_mkOrbitNormal]

end IsSmoothTube

variable (I IM) in
include I in
/-- **Linearization at a fixed point** (Bochner). Near a fixed point `x` a smooth action of a
compact Lie group is equivalent to an orthogonal representation `ρ` of `G` on some `ℝᵐ`: there is an
injective local diffeomorphism `ψ : ℝᵐ → M` with `ψ(0) = x` and `ψ(ρ(g) v) = g ψ(v)`. -/
theorem exists_linearization [SecondCountableTopology M] (hfix : ∀ g : G, g • x = x) :
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ)
      (ψ : EuclideanSpace ℝ (Fin m) → M), Continuous ρ ∧
        IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) IM ∞ ψ ∧ Injective ψ ∧ ψ 0 = x ∧
        ∀ (g : G) (v : EuclideanSpace ℝ (Fin m)), ψ (orthogonalOp ρ g v) = g • ψ v := by
  obtain ⟨m, ρ, hρ, φ, hφ, h0⟩ := exists_isSmoothTube I IM (G := G) x
  let _ := orthogonalDistribMulAction ρ
  let c : G →* stabilizer G x := (MonoidHom.id G).codRestrict _ hfix
  refine ⟨m, ρ.comp c, fun v ↦ φ (TwistedProduct.mk 1 v),
    hρ.comp (continuous_id.subtype_mk _), hφ.isLocalDiffeomorph_mk_one hfix, ?_, h0, fun g v ↦ ?_⟩
  · exact hφ.injective.comp mk_one_injective
  · have h : orthogonalOp (ρ.comp c) g v = c g • v := rfl
    change φ _ = _
    rw [h, TwistedProduct.mk_one_smul, hφ.equivariant]
    rfl

end Fixed

end TopComb
