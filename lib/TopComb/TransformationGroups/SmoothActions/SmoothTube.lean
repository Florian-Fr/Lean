module

public import TopComb.TransformationGroups.SmoothActions.TwistedManifold
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TopComb.TransformationGroups.LinearSlice

/-!
# Smooth tubes

Let `H` be a closed subgroup of a compact Lie group `G`, let `H` act smoothly on a manifold `S`,
and let `M` be a smooth `G`-manifold. A **smooth tube** `φ : G ×_H S → M` is an injective
equivariant local diffeomorphism, that is, an equivariant diffeomorphism onto an open subset of
`M` (T. tom Dieck, *Transformation Groups*, Theorem I.5.6, p. 40).

* `IsSmoothTube`: the notion; `IsSmoothTube.isOpenEmbedding`, `IsSmoothTube.exists_diffeomorph`: a
  smooth tube is an open embedding, and a diffeomorphism onto its open image;
* `isSmoothTube_of_diffeomorph`: conversely, equivariant diffeomorphisms onto open subsets are
  smooth tubes;
* `isSmoothTube_lift`: a smooth equivariant map `σ : S → M` induces a smooth tube
  `[g, s] ↦ g σ(s)` if `g σ(s) = σ(s')` only for `g ∈ H` and `s' = g s`, the differentials of
  `G × S → M`, `(g, s) ↦ g σ(s)`, at the points `(e, s)` are surjective, and the dimensions agree;
* `orthogonalDistribMulAction`, `isSmoothSubgroupAction_orthogonal`: the action on `ℝᵐ` of an
  orthogonal representation of `H`, and its smoothness.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module TauCeti

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open TwistedProduct

/-! ### Orthogonal representations -/

section Orthogonal

variable {L : Type*} [Group L] {m : ℕ}

/-- The action of `L` on `ℝᵐ` by linear maps, given by an orthogonal representation
`ρ : L → O(m)`. It is a definition, to be used through `letI`. -/
abbrev orthogonalDistribMulAction (ρ : L →* Matrix.orthogonalGroup (Fin m) ℝ) :
    DistribMulAction L (EuclideanSpace ℝ (Fin m)) where
  toMulAction := orthogonalMulAction ρ
  smul_zero l := map_zero (orthogonalOp ρ l)
  smul_add l := map_add (orthogonalOp ρ l)

/-- The action of an orthogonal representation commutes with scalars. -/
theorem smulCommClass_orthogonalDistribMulAction
    (ρ : L →* Matrix.orthogonalGroup (Fin m) ℝ) :
    letI := orthogonalDistribMulAction ρ
    SMulCommClass L ℝ (EuclideanSpace ℝ (Fin m)) :=
  letI := orthogonalDistribMulAction ρ
  ⟨fun l c v ↦ map_smul (orthogonalOp ρ l) c v⟩

end Orthogonal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {H : Subgroup G}

/-- An orthogonal representation of a closed subgroup is a smooth action on `ℝᵐ`. -/
theorem isSmoothSubgroupAction_orthogonal (hH : IsClosed (H : Set G)) {m : ℕ}
    (ρ : H →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ) :
    letI := orthogonalDistribMulAction ρ
    IsSmoothSubgroupAction I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) hH :=
  letI := orthogonalDistribMulAction ρ
  haveI := smulCommClass_orthogonalDistribMulAction ρ
  haveI : ContinuousSMul H (EuclideanSpace ℝ (Fin m)) := continuousSMul_orthogonalMulAction ρ hρ
  isSmoothSubgroupAction_linear I hH _

/-! ### Smooth tubes -/

variable [I.Boundaryless] [CompactSpace G]
  {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
  {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [IS.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S] [T2Space S]
  [MulAction H S] {hH : IsClosed (H : Set G)}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]

/-- **Smooth tubes.** An equivariant injective local diffeomorphism `φ : G ×_H S → M`, for a smooth
action of the closed subgroup `H` on `S`: a `G`-diffeomorphism of `G ×_H S` onto an open subset of
the `G`-manifold `M`. -/
structure IsSmoothTube (hS : IsSmoothSubgroupAction I IS S hH) (φ : TwistedProduct H S → M) :
    Prop where
  /-- The map is equivariant. -/
  equivariant : ∀ (g : G) (z : TwistedProduct H S), φ (g • z) = g • φ z
  /-- The map is injective. -/
  injective : Injective φ
  /-- The map is a local diffeomorphism. -/
  isLocalDiffeomorph :
    letI := smoothChartedSpace I hS
    IsLocalDiffeomorph 𝓘(ℝ, SmoothModelSpace I H ES) IM ∞ φ

namespace IsSmoothTube

variable {I IM} {hS : IsSmoothSubgroupAction I IS S hH} {φ : TwistedProduct H S → M}

/-- A smooth tube is a smooth map. -/
theorem contMDiff (hφ : IsSmoothTube I IM hS φ) :
    letI := smoothChartedSpace I hS
    ContMDiff 𝓘(ℝ, SmoothModelSpace I H ES) IM ∞ φ :=
  letI := smoothChartedSpace I hS
  hφ.isLocalDiffeomorph.contMDiff

/-- A smooth tube is an open embedding. -/
theorem isOpenEmbedding (hφ : IsSmoothTube I IM hS φ) : IsOpenEmbedding φ :=
  letI := smoothChartedSpace I hS
  .of_continuous_injective_isOpenMap hφ.contMDiff.continuous hφ.injective
    hφ.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap

/-- A smooth tube sends `[g, s]` to `g φ[e, s]`. -/
theorem apply_mk (hφ : IsSmoothTube I IM hS φ) (g : G) (s : S) :
    φ (TwistedProduct.mk g s) = g • φ (TwistedProduct.mk 1 s) := by
  rw [mk_eq_smul_mk_one, hφ.equivariant]

/-- The image of a smooth tube, an open subset of the manifold. -/
def image (hφ : IsSmoothTube I IM hS φ) : TopologicalSpace.Opens M :=
  ⟨range φ, hφ.isOpenEmbedding.isOpen_range⟩

/-- **A smooth tube is a diffeomorphism of `G ×_H S` onto its open image.** -/
theorem exists_diffeomorph (hφ : IsSmoothTube I IM hS φ) :
    letI := smoothChartedSpace I hS
    ∃ Φ : TwistedProduct H S ≃ₘ^∞⟮𝓘(ℝ, SmoothModelSpace I H ES), IM⟯ hφ.image,
      ∀ z, (Φ z : M) = φ z :=
  letI := smoothChartedSpace I hS
  ⟨hφ.isLocalDiffeomorph.diffeomorphOfInjective hφ.injective,
    hφ.isLocalDiffeomorph.coe_diffeomorphOfInjective_apply hφ.injective⟩

/-- The image of a smooth tube is invariant. -/
theorem smul_mem_image (hφ : IsSmoothTube I IM hS φ) (g : G) {y : M} (hy : y ∈ hφ.image) :
    g • y ∈ hφ.image := by
  obtain ⟨z, rfl⟩ := hy
  exact ⟨g • z, hφ.equivariant g z⟩

/-- The isotropy group of `φ[e, s]` is the isotropy group `H_s`. -/
theorem stabilizer_apply_mk_one (hφ : IsSmoothTube I IM hS φ) (s : S) :
    stabilizer G (φ (TwistedProduct.mk 1 s)) = (stabilizer H s).map H.subtype := by
  rw [← stabilizer_mk_one]
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hφ.equivariant, hφ.injective.eq_iff]

end IsSmoothTube

/-- An equivariant diffeomorphism of `G ×_H S` onto an open subset of `M` is a smooth tube. -/
theorem isSmoothTube_of_diffeomorph {hS : IsSmoothSubgroupAction I IS S hH}
    (U : TopologicalSpace.Opens M) :
    letI := smoothChartedSpace I hS
    ∀ Φ : TwistedProduct H S ≃ₘ^∞⟮𝓘(ℝ, SmoothModelSpace I H ES), IM⟯ U,
      (∀ (g : G) (z : TwistedProduct H S), (Φ (g • z) : M) = g • (Φ z : M)) →
        IsSmoothTube I IM hS fun z ↦ (Φ z : M) :=
  letI := smoothChartedSpace I hS
  fun Φ hΦ ↦ ⟨hΦ, Subtype.val_injective.comp Φ.injective,
    fun z ↦ (Φ.isLocalDiffeomorph z).comp (hg := isLocalDiffeomorph_subtype_val (Φ z))⟩

/-! ### Smooth tubes from slices -/

variable [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [ContMDiffSMul I IM ∞ G M]

omit [FiniteDimensional ℝ E] [T2Space G] [I.Boundaryless] [CompactSpace G]
  [FiniteDimensional ℝ ES] [IS.Boundaryless] [IsManifold IS ∞ S] [T2Space S] [MulAction H S]
  [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] in
/-- The map `(g, s) ↦ g σ(s)` is a submersion at `(g, s)` if it is one at `(e, s)`. -/
theorem surjective_mfderiv_smul_of_one {σ : S → M} (hσ : ContMDiff IS IM ∞ σ) {s : S}
    (h : Surjective (mfderiv (I.prod IS) IM (fun p : G × S ↦ p.1 • σ p.2) (1, s))) (g : G) :
    Surjective (mfderiv (I.prod IS) IM (fun p : G × S ↦ p.1 • σ p.2) (g, s)) := by
  set F : G × S → M := fun p ↦ p.1 • σ p.2
  have hF : ContMDiff (I.prod IS) IM ∞ F := contMDiff_fst.smul (hσ.comp contMDiff_snd)
  let L : G × S → G × S := fun p ↦ (g * p.1, p.2)
  have hL : ContMDiff (I.prod IS) (I.prod IS) ∞ L :=
    (contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd
  have hcomp : F ∘ L = (fun y : M ↦ g • y) ∘ F := funext fun p ↦ mul_smul g p.1 (σ p.2)
  have hsm : ContMDiff IM IM ∞ (fun y : M ↦ g • y) :=
    ContMDiffSMul.contMDiff_const_smul (I := I) (I' := IM) (n := ∞) g
  have hinv : Surjective (mfderiv IM IM (fun y : M ↦ g • y) (F (1, s))) :=
    ((Diffeomorph.smul I IM ∞ g).isInvertible_mfderiv (by simp)).surjective
  have hL1 : L (1, s) = (g, s) := by simp [L]
  have h1 (v) := mfderiv_comp_apply_of_eq (1, s) (hF.mdifferentiable (by simp) (g, s))
    (hL.mdifferentiable (by simp) (1, s)) hL1 v
  have h2 (v) := mfderiv_comp_apply (1, s) (hsm.mdifferentiable (by simp) _)
    (hF.mdifferentiable (by simp) (1, s)) v
  intro w
  obtain ⟨u, hu⟩ := hinv w
  obtain ⟨v, rfl⟩ := h u
  refine ⟨mfderiv (I.prod IS) (I.prod IS) L (1, s) v, ?_⟩
  have h1' := h1 v
  rw [hcomp] at h1'
  exact h1'.symm.trans ((h2 v).trans hu)

omit [IM.Boundaryless] in
/-- **Smooth tubes from smooth slices.** Let `σ : S → M` be a smooth equivariant map on the
`H`-manifold `S`, such that `g σ(s) = σ(s')` only for `g ∈ H` and `s' = g s`, the differentials at
the points `(e, s)` of `G × S → M`, `(g, s) ↦ g σ(s)`, are surjective, and
`dim G + dim S = dim M + dim H`. Then `G ×_H S → M`, `[g, s] ↦ g σ(s)`, is a smooth tube. -/
theorem isSmoothTube_lift (hS : IsSmoothSubgroupAction I IS S hH) {σ : S → M}
    (hσ : ContMDiff IS IM ∞ σ) (hequi : ∀ (h : H) (s : S), (h : G) • σ s = σ (h • s))
    (hinj : ∀ (g : G) (s s' : S), g • σ s = σ s' → ∃ h : H, (h : G) = g ∧ h • s = s')
    (hsurj : ∀ s : S, Surjective (mfderiv (I.prod IS) IM (fun p : G × S ↦ p.1 • σ p.2) (1, s)))
    (hdim : finrank ℝ E + finrank ℝ ES = finrank ℝ EM + finrank ℝ (SubgroupModelSpace I H)) :
    IsSmoothTube I IM hS
      (lift (fun g s ↦ g • σ s) fun g h s ↦ by rw [mul_smul, hequi]) := by
  let _ := smoothChartedSpace I hS
  have := isManifold_smooth I hS
  set φ : TwistedProduct H S → M := lift (fun g s ↦ g • σ s) fun g h s ↦ by rw [mul_smul, hequi]
  have hφ (g : G) (s : S) : φ (mk g s) = g • σ s := lift_mk _ _ g s
  have hF : ContMDiff (I.prod IS) IM ∞ (fun p : G × S ↦ p.1 • σ p.2) :=
    contMDiff_fst.smul (hσ.comp contMDiff_snd)
  have hcomp : φ ∘ (mk' : G × S → TwistedProduct H S) = fun p : G × S ↦ p.1 • σ p.2 :=
    funext fun p ↦ hφ p.1 p.2
  have hsm : ContMDiff 𝓘(ℝ, SmoothModelSpace I H ES) IM ∞ φ :=
    (contMDiff_iff_comp_mk' I hS).2 (by simpa only [hφ] using hF)
  refine ⟨fun g ↦ ind fun g' s ↦ by rw [smul_mk, hφ, hφ, mul_smul], ?_, fun z ↦ ?_⟩
  · refine ind fun g s ↦ ind fun g' s' h ↦ ?_
    rw [hφ, hφ] at h
    obtain ⟨k, hk, hks⟩ := hinj (g'⁻¹ * g) s s' (by rw [mul_smul, h, inv_smul_smul])
    refine mk_eq_mk_iff.2 ⟨k⁻¹, ?_, by rw [← hks, inv_smul_smul]⟩
    rw [Subgroup.coe_inv, hk]
    group
  · obtain ⟨p, rfl⟩ := mk'_surjective z
    have hd : finrank ℝ (SmoothModelSpace I H ES) = finrank ℝ EM := by
      have h := finrank_smoothModelSpace_add (ES := ES) I hH
      omega
    have hs : Surjective (mfderiv 𝓘(ℝ, SmoothModelSpace I H ES) IM φ (mk' p)) := by
      intro w
      obtain ⟨v, hv⟩ := surjective_mfderiv_smul_of_one I IM hσ (hsurj p.2) p.1 w
      refine ⟨mfderiv (I.prod IS) 𝓘(ℝ, SmoothModelSpace I H ES) mk' p v, ?_⟩
      have h := mfderiv_comp_apply p (hsm.mdifferentiable (by simp) _)
        ((contMDiff_mk' I hS).mdifferentiable (by simp) p) v
      rw [hcomp] at h
      exact h.symm.trans hv
    have hi : Injective (mfderiv 𝓘(ℝ, SmoothModelSpace I H ES) IM φ (mk' p)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (mfderiv 𝓘(ℝ, SmoothModelSpace I H ES) IM φ (mk' p)).toLinearMap) hd).2 hs
    exact isLocalDiffeomorphAt_of_injective_mfderiv hsm.contMDiffOn isOpen_univ (mem_univ _)
      BoundarylessManifold.isInteriorPoint (by simp) hi hd

end TopComb
