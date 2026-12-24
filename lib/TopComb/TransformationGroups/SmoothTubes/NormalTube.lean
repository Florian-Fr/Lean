module

public import TopComb.TransformationGroups.SmoothTubes.Isotopy
public import TopComb.TransformationGroups.EquivariantTubularNeighborhood.InvariantRadius
public import TopComb.TransformationGroups.SmoothNormalBundles.EquivariantNormalBundle
public import PaperLib.Geometry.Manifold.CompactLieSlice.OrthogonalSlice
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Noncompact
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Radial
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Map
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Metric
public import TauCeti.Geometry.Manifold.Diffeomorph.Tangent

/-!
# The equivariant normal bundle of an embedding and its invariant tube

Let the compact Lie group `G` act smoothly on the manifolds `A` and `M` and let `f : A → M` be an
equivariant smooth embedding with closed image. The normal bundle of `f`, with fibres
`T_{f x} M / T_x A`, is a smooth `G`-vector bundle, where `g` acts by its differential, and the
exponential map of an invariant Riemannian metric on `M` maps a neighbourhood of the zero section
equivariantly and diffeomorphically onto a neighbourhood of `f(A)`. A compression of the fibres by
an invariant function gives an open invariant tube, defined on the whole normal bundle
(G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
Theorem VI.2.2, p. 306).

* `TopComb.embeddingNormalBundleMulAction`: the action of `G` on the normal bundle;
* `TopComb.isSmoothGVectorBundle_normalBundle`: the normal bundle is a smooth `G`-vector bundle;
* `TopComb.exists_isInvariantTube_of_invariantMetric`: the open invariant tube, with image in a
  given neighbourhood of `f(A)`.
-/

@[expose] public section

noncomputable section

open Bundle Set Filter Function Manifold Module TauCeti

open scoped Topology ContDiff Manifold InnerProductSpace

namespace TopComb

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [MulAction G A]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]

section Compression

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ξ : A → Type*} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, NormedAddCommGroup (ξ x)] [∀ x, InnerProductSpace ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [IsContMDiffRiemannianBundle IA ∞ F ξ]
  [MulAction G (TotalSpace F ξ)] {f : A → M}

omit [FiniteDimensional ℝ EM] in
/-- **Compression of the fibres.** Let the euclidean `G`-vector bundle `ξ` have an equivariant
partial diffeomorphism `Φ` to `M` that is `f` on the zero section and is defined on the vectors of
length at most `r`, for a positive continuous function `r` on `A`. Then there is an open invariant
tube on the whole of `E(ξ)` with image in the image of `Φ`. -/
theorem exists_isInvariantTube_of_partialDiffeomorph [LieGroup I ∞ G] [CompactSpace G]
    [IsManifold IA ∞ A] [IA.Boundaryless] [T2Space A]
    [SigmaCompactSpace A] [ContMDiffSMul I IA ∞ G A]
    (h : IsSmoothGVectorBundle I IA G F ξ)
    (hnorm : ∀ (g : G) (p : TotalSpace F ξ), ‖(g • p).2‖ = ‖p.2‖)
    (Φ : PartialDiffeomorph (IA.prod 𝓘(ℝ, F)) IM (TotalSpace F ξ) M ∞)
    (hΦ0 : ∀ x, Φ ⟨x, 0⟩ = f x) (hΦg : ∀ (g : G) p, Φ (g • p) = g • Φ p)
    {r : A → ℝ} (hr : Continuous r) (hrpos : ∀ x, 0 < r x)
    (hsrc : {p : TotalSpace F ξ | ‖p.2‖ ≤ r p.proj} ⊆ Φ.source) :
    ∃ φ : TotalSpace F ξ → M, IsInvariantTube G IA IM f φ ∧ range φ ⊆ Φ.target := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G A := ContMDiffSMul.continuousSMul (I := I) (I' := IA) ∞
  obtain ⟨ρ, hρ, hρpos, hρr, hρg⟩ :=
    exists_invariant_contMDiff_pos_le (G := G) I (IM := IA) hr hrpos
  let R := vectorBundleRadialPartialDiffeomorphOfRadius (F := F) (V := ξ) hρ hρpos
  have hRs : ∀ p, p ∈ R.source := fun p ↦ by
    rw [vectorBundleRadialPartialDiffeomorphOfRadius_source]; exact mem_univ p
  have hRt : ∀ p, R p ∈ Φ.source := fun p ↦ hsrc <| by
    have h1 : R p ∈ R.target := R.map_source (hRs p)
    rw [vectorBundleRadialPartialDiffeomorphOfRadius_target] at h1
    exact (le_of_lt h1).trans (hρr _)
  have hR : ∀ p, R p = fiberScale (ρ p.proj * (Real.sqrt (1 + ‖p.2‖ ^ 2))⁻¹) p := fun p ↦ by
    rw [vectorBundleRadialPartialDiffeomorphOfRadius_apply, vectorBundleScalarDiffeomorph_apply,
      TotalSpace.radialMap_apply, smul_smul]
    rfl
  refine ⟨fun p ↦ Φ (R p), ⟨fun p ↦ ?_, fun p q hpq ↦ ?_, fun g p ↦ ?_, fun x ↦ ?_⟩, ?_⟩
  · exact (R.isLocalDiffeomorphAt _ _ _ (hRs p)).comp _ _ (Φ.isLocalDiffeomorphAt _ _ _ (hRt p))
  · exact R.injOn (hRs p) (hRs q) (Φ.injOn (hRt p) (hRt q) hpq)
  · have h1 : R (g • p) = g • R p := by
      rw [hR, hR, h.smul_fiberScale, hnorm, h.proj_smul, hρg]
    rw [h1, hΦg]
  · have h1 : R ⟨x, 0⟩ = ⟨x, 0⟩ := by rw [hR, fiberScale_mk, _root_.smul_zero]
    rw [h1, hΦ0]
  · rintro _ ⟨p, rfl⟩
    exact Φ.map_source (hRt p)

end Compression

section Normal

/-- The exponent `∞` is not `0`. -/
theorem infty_ne_zero' : (∞ : ℕ∞ω) ≠ 0 := by simp

/-- The exponent `∞` satisfies `∞ + 1 ≤ ∞`. -/
theorem infty_add_one_le : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (f : SmoothEmbedding IA IM ∞ A M)

/-- The fibre `T_{f x} M / T_x A` of the normal bundle of the smooth embedding `f`. -/
abbrev NormalFiber (x : A) : Type _ := f.NormalSpace x infty_ne_zero'

variable [ContMDiffSMul I IM ∞ G M] (hf : ∀ (g : G) (x : A), f (g • x) = g • f x)

variable (P) in
/-- **The action on the normal bundle.** The element `g` maps the class of `v ∈ T_{f x} M` to the
class of `dg(v)`. -/
@[instance_reducible]
def embeddingNormalBundleMulAction : MulAction G (TotalSpace P (NormalFiber f)) where
  smul g := f.normalBundleMap f infty_ne_zero' infty_ne_zero' (u := fun x ↦ g • x)
    (v := fun y ↦ g • y) (funext fun x ↦ (hf g x).symm)
  one_smul p := by
    have key : ∀ (u : A → A) (v : M → M) (h : v ∘ f = f ∘ u), u = id → v = id →
        f.normalBundleMap (K := P) (K' := P) f infty_ne_zero' infty_ne_zero' h p = p := by
      rintro u v h rfl rfl
      exact congrFun (f.normalBundleMap_id infty_ne_zero') p
    exact key _ _ _ (funext fun x ↦ one_smul G x) (funext fun y ↦ one_smul G y)
  mul_smul g g' p := by
    have key : ∀ (u : A → A) (v : M → M) (h : v ∘ f = f ∘ u),
        u = (fun x ↦ g • x) ∘ (fun x ↦ g' • x) → v = (fun y ↦ g • y) ∘ (fun y ↦ g' • y) →
        f.normalBundleMap (K := P) (K' := P) f infty_ne_zero' infty_ne_zero' h p =
          f.normalBundleMap (K := P) (K' := P) f infty_ne_zero' infty_ne_zero'
            (u := fun x ↦ g • x) (v := fun y ↦ g • y) (funext fun x ↦ (hf g x).symm)
            (f.normalBundleMap (K := P) (K' := P) f infty_ne_zero' infty_ne_zero'
              (u := fun x ↦ g' • x) (v := fun y ↦ g' • y) (funext fun x ↦ (hf g' x).symm) p) := by
      rintro u v h rfl rfl
      exact congrFun (f.normalBundleMap_comp f f infty_ne_zero' infty_ne_zero' infty_ne_zero'
        (mdifferentiable_translation I g') (mdifferentiable_translation I g)
        (funext fun x ↦ (hf g' x).symm) (funext fun x ↦ (hf g x).symm)) p
    exact key _ _ _ (funext fun x ↦ mul_smul g g' x) (funext fun y ↦ mul_smul g g' y)

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EM] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] in
/-- The value of the action on the class of a tangent vector. -/
theorem normalBundle_smul_normalClass (g : G) (x : A) (w : TangentSpace IM (f x)) :
    letI := embeddingNormalBundleMulAction I P f hf
    g • (⟨x, f.normalClass x infty_ne_zero' w⟩ : TotalSpace P (NormalFiber f)) =
      ⟨g • x, f.normalClass (g • x) infty_ne_zero'
        (tangentSpaceCast IM (g • f x) (f (g • x)) (mfderiv IM IM (fun y ↦ g • y) (f x) w))⟩ := by
  refine (f.normalBundleMap_apply f infty_ne_zero' infty_ne_zero' _ _).trans ?_
  exact congrArg (TotalSpace.mk (g • x))
    (f.normalMap_normalClass f infty_ne_zero' infty_ne_zero' _ w)

/-- The vector of `T M` over `f x` that is orthogonal to `f(A)` and represents a vector of the
normal bundle over `x`. -/
def normalRep [RiemannianBundle fun y : M ↦ TangentSpace IM y] (p : TotalSpace P (NormalFiber f)) :
    TangentBundle IM M :=
  ⟨f p.proj, f.normalRepresentative p.proj infty_ne_zero' p.2⟩

variable [IsManifold IA ∞ A] [IsManifold IM ∞ M]
  [RiemannianBundle fun y : M ↦ TangentSpace IM y]

/-- **The equivariant normal bundle.** The normal bundle of an equivariant smooth embedding is a
smooth `G`-vector bundle. -/
theorem isSmoothGVectorBundle_normalBundle [IsManifold I ∞ G] [ContMDiffSMul I IA ∞ G A]
    [IsContMDiffRiemannianBundle IM ∞ EM fun y : M ↦ TangentSpace IM y]
    (hdim : finrank ℝ P = finrank ℝ EM - finrank ℝ EA) :
    haveI : IsManifold IA 1 A := .of_le (n := ∞) (by simp)
    haveI : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
    letI := f.normalSpaceFiberBundle infty_ne_zero' hdim
    letI := embeddingNormalBundleMulAction I P f hf
    IsSmoothGVectorBundle I IA G P (NormalFiber f) := by
  have : IsManifold IA 1 A := .of_le (n := ∞) (by simp)
  have : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold IA (∞ + 1) A := by simpa using (inferInstance : IsManifold IA ∞ A)
  have : IsManifold IM (∞ + 1) M := by simpa using (inferInstance : IsManifold IM ∞ M)
  let _ := f.normalSpaceFiberBundle infty_ne_zero' hdim
  let _ := embeddingNormalBundleMulAction I P f hf
  have : ContMDiffConstSMul IM ∞ G M := ⟨fun g ↦
    ContMDiffSMul.contMDiff_const_smul (I := I) (I' := IM) (n := ∞) g⟩
  refine ⟨fun g x ↦ ⟨(f.normalMap f infty_ne_zero' infty_ne_zero' (u := fun x ↦ g • x)
    (v := fun y ↦ g • y) (EventuallyEq.of_eq (funext fun x ↦ (hf g x).symm))).toLinearMap,
    fun v ↦ f.normalBundleMap_apply f infty_ne_zero' infty_ne_zero' _ _⟩, ?_⟩
  let S : G × TotalSpace P (NormalFiber f) → TotalSpace EM ((f : A → M) *ᵖ (TangentSpace IM)) :=
    fun q ↦ ⟨q.1 • q.2.proj, tangentSpaceCast IM (q.1 • f q.2.proj) (f (q.1 • q.2.proj))
      (mfderiv IM IM (fun y ↦ q.1 • y) (f q.2.proj)
        (f.normalRepresentative q.2.proj infty_ne_zero' q.2.2))⟩
  have hS : ContMDiff (I.prod (IA.prod 𝓘(ℝ, P))) (IA.prod 𝓘(ℝ, EM)) ∞ S := by
    refine (Pullback.contMDiff_iff (E := TangentSpace IM) f f.contMDiff).2 ⟨?_, ?_⟩
    · exact (contMDiff_smul (I := I) (I' := IA) (n := ∞)).comp
        (contMDiff_fst.prodMk ((contMDiff_proj _).comp contMDiff_snd))
    · have h1 : ContMDiff (I.prod (IA.prod 𝓘(ℝ, P))) (IM.prod 𝓘(ℝ, EM)) ∞
          (fun q : G × TotalSpace P (NormalFiber f) ↦ q.1 • normalRep f q.2) :=
        (contMDiff_smul (I := I) (I' := IM.tangent) (n := ∞)).comp
          (contMDiff_fst.prodMk
            ((f.contMDiff_normalRepresentative infty_ne_zero' infty_add_one_le hdim).comp
              contMDiff_snd))
      refine h1.congr fun q ↦ ?_
      rw [TangentBundle.smul_eq_tangentMap]
      exact TotalSpace.ext (hf _ _) (heq_tangentSpaceCast (hf _ _).symm _)
  refine ((f.contMDiff_normalQuotientMap infty_ne_zero' infty_add_one_le hdim).comp hS).congr
    fun q ↦ ?_
  obtain ⟨g, x, v⟩ := q
  have h2 := normalBundle_smul_normalClass (P := P) I f hf g x
    (f.normalRepresentative x infty_ne_zero' v)
  rw [f.normalClass_normalRepresentative] at h2
  exact h2.trans (f.normalQuotientMap_apply infty_ne_zero' (S (g, ⟨x, v⟩))).symm

variable (hinv : ∀ (a : G) (y : M) (v w : TangentSpace IM y),
  inner ℝ (mfderiv IM IM (a • ·) y v) (mfderiv IM IM (a • ·) y w) = inner ℝ v w)

omit [FiniteDimensional ℝ EM] [MulAction G M] [IsManifold IM ∞ M] in
/-- The identification of the tangent spaces at equal points preserves the inner product. -/
theorem inner_tangentSpaceCast {y z : M} (h : y = z) (v w : TangentSpace IM y) :
    inner ℝ (tangentSpaceCast IM y z v) (tangentSpaceCast IM y z w) = inner ℝ v w := by
  subst h
  rfl

omit [FiniteDimensional ℝ EA] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
omit [IsManifold IA ∞ A] in
include hinv in
/-- For an invariant Riemannian metric the orthogonal representatives are equivariant. -/
theorem normalRep_smul [ContMDiffSMul I IA ∞ G A] (g : G) (p : TotalSpace P (NormalFiber f)) :
    haveI : ContMDiffConstSMul IM ∞ G M := ⟨fun g ↦
      ContMDiffSMul.contMDiff_const_smul (I := I) (I' := IM) (n := ∞) g⟩
    letI := embeddingNormalBundleMulAction I P f hf
    normalRep f (g • p) = g • normalRep f p := by
  have : ContMDiffConstSMul IM ∞ G M := ⟨fun g ↦
    ContMDiffSMul.contMDiff_const_smul (I := I) (I' := IM) (n := ∞) g⟩
  let _ := embeddingNormalBundleMulAction I P f hf
  obtain ⟨x, v⟩ := p
  let w : TangentSpace IM (f x) := f.normalRepresentative x infty_ne_zero' v
  let w' : TangentSpace IM (f (g • x)) :=
    tangentSpaceCast IM (g • f x) (f (g • x)) (mfderiv IM IM (fun y ↦ g • y) (f x) w)
  have h1 : g • (⟨x, v⟩ : TotalSpace P (NormalFiber f)) =
      ⟨g • x, f.normalClass (g • x) infty_ne_zero' w'⟩ := by
    have h2 := normalBundle_smul_normalClass (P := P) I f hf g x w
    rwa [f.normalClass_normalRepresentative] at h2
  have hsurj : Surjective (mfderiv IA IA (fun x ↦ g • x) x) :=
    ((Diffeomorph.smul I IA ∞ g).isInvertible_mfderiv (x := x) (by simp)).bijective.surjective
  have h3 : w' ∈ (f.tangentRange (g • x) infty_ne_zero')ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [← f.map_tangentRange_mfderiv f infty_ne_zero' infty_ne_zero' (u := fun x ↦ g • x)
      (v := fun y ↦ g • y) (mdifferentiable_translation I g _)
      (EventuallyEq.of_eq (funext fun x ↦ (hf g x).symm)) hsurj] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    refine (inner_tangentSpaceCast (hf g x).symm _ _).trans ((hinv g (f x) t w).trans ?_)
    exact Submodule.inner_right_of_mem_orthogonal ht
      (f.normalRepresentative_mem_orthogonal x infty_ne_zero' v)
  rw [h1]
  have h4 : f.normalRepresentative (g • x) infty_ne_zero'
      (f.normalClass (g • x) infty_ne_zero' w') = w' :=
    (f.normalRepresentative_eq_iff _ _ _ _).2 ⟨h3, rfl⟩
  rw [TangentBundle.smul_eq_tangentMap]
  refine (congrArg (TotalSpace.mk (f (g • x))) h4).trans ?_
  exact TotalSpace.ext (hf _ _) (heq_tangentSpaceCast (hf _ _).symm _)

include hinv in
/-- **The invariant tube of an equivariant embedding.** Let the compact Lie group `G` act smoothly
on `A` and on `M`, let `M` have an invariant Riemannian metric, and let `f : A → M` be an
equivariant smooth embedding with closed image. Then the normal bundle of `f` is an open invariant
tube of `f`, with image in a given open set `O ⊇ f(A)`. -/
theorem exists_isInvariantTube_of_invariantMetric [LieGroup I ∞ G] [CompactSpace G]
    [ContMDiffSMul I IA ∞ G A] [IA.Boundaryless] [IM.Boundaryless] [T2Space M]
    [SecondCountableTopology M]
    [IsContMDiffRiemannianBundle IM ∞ EM fun y : M ↦ TangentSpace IM y]
    (hclosed : IsClosed (range f)) (hdim : finrank ℝ P = finrank ℝ EM - finrank ℝ EA)
    {O : Set M} (hO : IsOpen O) (hfO : range f ⊆ O) :
    haveI : IsManifold IA 1 A := .of_le (n := ∞) (by simp)
    haveI : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
    letI := f.normalSpaceFiberBundle infty_ne_zero' hdim
    letI := embeddingNormalBundleMulAction I P f hf
    ∃ φ : TotalSpace P (NormalFiber f) → M, IsInvariantTube G IA IM f φ ∧ range φ ⊆ O := by
  have : IsManifold IA 1 A := .of_le (n := ∞) (by simp)
  have : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold IA (∞ + 1) A := by simpa using (inferInstance : IsManifold IA ∞ A)
  have : IsManifold IM (∞ + 1) M := by simpa using (inferInstance : IsManifold IM ∞ M)
  let _ := f.normalSpaceFiberBundle infty_ne_zero' hdim
  let _ := f.normalSpaceVectorBundle infty_ne_zero' hdim
  let _ := embeddingNormalBundleMulAction I P f hf
  have : ContMDiffConstSMul IM ∞ G M := ⟨fun g ↦
    ContMDiffSMul.contMDiff_const_smul (I := I) (I' := IM) (n := ∞) g⟩
  have h := isSmoothGVectorBundle_normalBundle (P := P) I f hf hdim
  rcases isEmpty_or_nonempty A with hA | hA
  · have hE : IsEmpty (TotalSpace P (NormalFiber f)) := ⟨fun p ↦ hA.false p.proj⟩
    exact ⟨fun p ↦ (hE.false p).elim, ⟨fun p ↦ (hE.false p).elim, fun p ↦ (hE.false p).elim,
      fun _ p ↦ (hE.false p).elim, fun x ↦ (hA.false x).elim⟩,
      by rintro _ ⟨p, -⟩; exact (hE.false p).elim⟩
  let _ : RiemannianBundle (NormalFiber f) := ⟨f.normalRiemannianMetric infty_ne_zero'⟩
  let _ : ∀ x, NormedAddCommGroup (NormalFiber f x) := fun x ↦ inferInstance
  let _ : ∀ x, InnerProductSpace ℝ (NormalFiber f x) := fun x ↦ inferInstance
  have := f.isContMDiffRiemannianBundle_normalRiemannianMetric (m := ∞) infty_ne_zero'
    infty_add_one_le hdim
  obtain ⟨Φ, r, hΦ, hr, -, hsrc, -, htar, -⟩ :=
    f.exists_partialDiffeomorph_normalExp_norm_le_subset hclosed hdim hO hfO
      (ε := fun _ ↦ 1) continuous_const fun _ ↦ one_pos
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space A := f.isEmbedding.t2Space
  have : SecondCountableTopology A := f.isEmbedding.isInducing.secondCountableTopology
  have : LocallyCompactSpace HA := IA.locallyCompactSpace
  have : LocallyCompactSpace A := ChartedSpace.locallyCompactSpace HA A
  -- The norm and the exponential map in terms of the orthogonal representatives.
  have hnorm : ∀ p : TotalSpace P (NormalFiber f), ‖p.2‖ = ‖(normalRep f p).2‖ := fun p ↦ by
    have h1 : inner ℝ p.2 p.2 = inner ℝ (normalRep f p).2 (normalRep f p).2 :=
      f.normalRiemannianMetric_inner infty_ne_zero' p.proj p.2 p.2
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  have hnorm' : ∀ (g : G) (z : TangentBundle IM M), ‖(g • z).2‖ = ‖z.2‖ := fun g z ↦ by
    have h1 : inner ℝ (g • z).2 (g • z).2 = inner ℝ z.2 z.2 := by
      rw [TangentBundle.smul_eq_tangentMap]
      exact hinv g z.proj z.2 z.2
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  have hrep : ∀ (g : G) (p : TotalSpace P (NormalFiber f)),
      normalRep f (g • p) = g • normalRep f p := normalRep_smul I f hf hinv
  have hΦ0 : ∀ x, Φ ⟨x, 0⟩ = f x := fun x ↦ by
    rw [hΦ]
    exact f.normalExp_zeroSection infty_ne_zero' x
  have hΦg : ∀ (g : G) p, Φ (g • p) = g • Φ p := fun g p ↦ by
    rw [hΦ, f.normalExp_apply, f.normalExp_apply]
    let e : TangentBundle IM M → M := fun z ↦ TauCeti.Manifold.riemannianExp IM M z.proj z.2
    change e (normalRep f (g • p)) = g • e (normalRep f p)
    rw [hrep, TangentBundle.smul_eq_tangentMap]
    exact (Manifold.riemannianExp_smul_eq I IM G hinv g (f p.proj) _).symm
  obtain ⟨φ, hφ, hφt⟩ := exists_isInvariantTube_of_partialDiffeomorph I (f := f) h
    (fun g p ↦ by rw [hnorm, hrep, hnorm', hnorm]) Φ hΦ0 hΦg r.contMDiff.continuous hr hsrc
  exact ⟨φ, hφ, hφt.trans htar⟩

end Normal

end TopComb
