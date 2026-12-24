module

public import TopComb.TransformationGroups.SmoothTubes.NormalTube
public import TopComb.TransformationGroups.SmoothTubes.ClosedTube

/-!
# Existence and uniqueness of invariant tubular neighbourhoods

Let the compact Lie group `G` act smoothly on the manifolds `A` and `M` and let `f : A → M` be an
equivariant smooth embedding with closed image, for a Hausdorff manifold `M` without boundary with
a countable base. The image `f(A)` has an open and a closed invariant tubular neighbourhood, and any
two open, or any two closed, invariant tubular neighbourhoods are equivariantly isotopic
(G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
Theorem VI.2.2, p. 306, and Theorem VI.2.6, p. 310).

* `TopComb.SmoothGVectorBundle`: a smooth `G`-vector bundle over `A` as one object;
* `TopComb.exists_isInvariantTube`, `TopComb.exists_isClosedInvariantTube`: the existence, with
  image in a given open neighbourhood of `f(A)`;
* `TopComb.IsInvariantTube.exists_tubeIsotopic`, `TopComb.exists_closedTubeIsotopic`: the
  uniqueness.
-/

@[expose] public section

noncomputable section

open Bundle Set Filter Function Manifold Module TauCeti

open scoped Topology ContDiff Manifold

namespace TopComb

universe u v w

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] (IA : ModelWithCorners ℝ EA HA)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {A : Type u} [TopologicalSpace A] [ChartedSpace HA A] [MulAction G A]

variable (G A) in
/-- **Smooth `G`-vector bundle over `A`**, as one object: the fibres, the topology and the action
on the total space, and the local trivializations with smooth transition functions. -/
structure SmoothGVectorBundle where
  /-- The model of the fibres. -/
  Model : Type v
  [normedAddCommGroup : NormedAddCommGroup Model]
  [normedSpace : NormedSpace ℝ Model]
  [finiteDimensional : FiniteDimensional ℝ Model]
  /-- The fibres. -/
  Fiber : A → Type w
  [topologicalSpaceTotal : TopologicalSpace (TotalSpace Model Fiber)]
  [topologicalSpace : ∀ x, TopologicalSpace (Fiber x)]
  [addCommGroup : ∀ x, AddCommGroup (Fiber x)]
  [module : ∀ x, Module ℝ (Fiber x)]
  [fiberBundle : FiberBundle Model Fiber]
  [vectorBundle : VectorBundle ℝ Model Fiber]
  [contMDiffVectorBundle : ContMDiffVectorBundle ∞ Model Fiber IA]
  [mulAction : MulAction G (TotalSpace Model Fiber)]
  /-- The action is smooth and linear on the fibres. -/
  isGBundle : IsSmoothGVectorBundle I IA G Model Fiber

namespace SmoothGVectorBundle

attribute [instance] normedAddCommGroup normedSpace finiteDimensional topologicalSpaceTotal
  topologicalSpace addCommGroup module fiberBundle vectorBundle contMDiffVectorBundle mulAction

variable {I IA}

/-- The total space of a smooth `G`-vector bundle. -/
abbrev Total (ξ : SmoothGVectorBundle.{u, v, w} I IA G A) : Type _ := TotalSpace ξ.Model ξ.Fiber

end SmoothGVectorBundle

variable {IA} [FiniteDimensional ℝ EA]
  {EM : Type w} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]
  [LieGroup I ∞ G] [CompactSpace G]
  [IsManifold IA ∞ A] [IA.Boundaryless] [ContMDiffSMul I IA ∞ G A]
  [IsManifold IM ∞ M] [IM.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [ContMDiffSMul I IM ∞ G M]
  (f : SmoothEmbedding IA IM ∞ A M) (hf : ∀ (g : G) (x : A), f (g • x) = g • f x)
  (hclosed : IsClosed (range f))

include hf hclosed

/-- **Open invariant tubular neighbourhoods (Bredon, *Introduction to Compact Transformation
Groups*, Theorem VI.2.2, p. 306).** Let the compact Lie group `G` act smoothly on `A` and `M` and
let `f : A → M` be an equivariant smooth embedding with closed image. Every open set that contains
`f(A)` contains the image of an open invariant tube `E(ξ) → M` of `f`. -/
theorem exists_isInvariantTube {O : Set M} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ (ξ : SmoothGVectorBundle.{u, 0, w} I IA G A) (φ : ξ.Total → M),
      IsInvariantTube G IA IM f φ ∧ range φ ⊆ O := by
  obtain ⟨g_met, hinv⟩ := Manifold.exists_invariant_contMDiffRiemannianMetric I IM G M
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace IM y) := ⟨g_met.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle IM ∞ EM (fun y : M ↦ TangentSpace IM y) :=
    ⟨g_met.inner, g_met.contMDiff, fun _ _ _ ↦ rfl⟩
  have : IsManifold IA 1 A := .of_le (n := ∞) (by simp)
  have : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold IA (∞ + 1) A := by simpa using (inferInstance : IsManifold IA ∞ A)
  have : IsManifold IM (∞ + 1) M := by simpa using (inferInstance : IsManifold IM ∞ M)
  let P := EuclideanSpace ℝ (Fin (finrank ℝ EM - finrank ℝ EA))
  have hdim : finrank ℝ P = finrank ℝ EM - finrank ℝ EA := finrank_euclideanSpace_fin
  obtain ⟨φ, hφ, hφO⟩ := exists_isInvariantTube_of_invariantMetric (P := P) I f hf hinv hclosed
    hdim hO hfO
  let _ := f.normalSpaceFiberBundle infty_ne_zero' hdim
  let _ := f.normalSpaceVectorBundle infty_ne_zero' hdim
  let _ := f.normalSpaceContMDiffVectorBundle infty_ne_zero' infty_add_one_le hdim
  let _ := embeddingNormalBundleMulAction I P f hf
  exact ⟨⟨P, NormalFiber f, isSmoothGVectorBundle_normalBundle (P := P) I f hf hdim⟩, φ, hφ, hφO⟩

/-- **Closed invariant tubular neighbourhoods (Bredon, *Introduction to Compact Transformation
Groups*, Theorem VI.2.2, p. 306).** Let the compact Lie group `G` act smoothly on `A` and `M` and
let `f : A → M` be an equivariant smooth embedding with closed image. Every open set that contains
`f(A)` contains the image of a closed invariant tube `D(ξ) → M` of `f`. -/
theorem exists_isClosedInvariantTube {O : Set M} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ (ξ : SmoothGVectorBundle.{u, 0, w} I IA G A)
      (γ : ContMDiffRiemannianMetric IA ∞ ξ.Model ξ.Fiber) (φ : unitDisc γ → M),
      IsClosedInvariantTube G IA IM f γ φ ∧ range φ ⊆ O := by
  obtain ⟨ξ, φ, hφ, hφO⟩ := exists_isInvariantTube I f hf hclosed hO hfO
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space A := f.isEmbedding.t2Space
  have : SecondCountableTopology A := f.isEmbedding.isInducing.secondCountableTopology
  have : LocallyCompactSpace HA := IA.locallyCompactSpace
  have : LocallyCompactSpace A := ChartedSpace.locallyCompactSpace HA A
  obtain ⟨γ, hγ⟩ := ξ.isGBundle.exists_isInvariantMetric
  refine ⟨ξ, γ, fun p ↦ φ p, ⟨hγ, φ, hφ, fun _ ↦ rfl⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact hφO ⟨p, rfl⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {ξ : A → Type*} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ IA]
  [MulAction G (TotalSpace F ξ)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  {η : A → Type*} [TopologicalSpace (TotalSpace F' η)]
  [∀ x, TopologicalSpace (η x)] [∀ x, AddCommGroup (η x)] [∀ x, Module ℝ (η x)]
  [FiberBundle F' η] [VectorBundle ℝ F' η] [ContMDiffVectorBundle ∞ F' η IA]
  [MulAction G (TotalSpace F' η)]

/-- **Uniqueness of open invariant tubular neighbourhoods (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.2.6, p. 310).** Let the compact Lie group `G` act smoothly on `A`
and `M` and let `f : A → M` be an equivariant smooth embedding with closed image. Any two open
invariant tubes `φ : E(ξ) → M` and `ψ : E(η) → M` of `f` are equivariantly isotopic. -/
theorem IsInvariantTube.exists_tubeIsotopic (hξ : IsSmoothGVectorBundle I IA G F ξ)
    (hη : IsSmoothGVectorBundle I IA G F' η) {φ : TotalSpace F ξ → M} {ψ : TotalSpace F' η → M}
    (hφ : IsInvariantTube G IA IM f φ) (hψ : IsInvariantTube G IA IM f ψ) :
    ∃ θ : SmoothBundleEquiv IA F ξ F' η, TubeIsotopic G IA IM f φ ψ θ := by
  have : ContinuousConstSMul G M := ⟨fun g ↦
    (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := IM) (n := ∞) g).continuous⟩
  obtain ⟨ζ, ρ, hρ, hρO⟩ := exists_isInvariantTube I f hf hclosed
    (hφ.isOpen_range.inter hψ.isOpen_range)
    (subset_inter hφ.range_subset_range hψ.range_subset_range)
  obtain ⟨θ₁, h₁⟩ := hρ.exists_tubeIsotopic_of_range_subset ζ.isGBundle hξ hφ
    (hρO.trans inter_subset_left)
  obtain ⟨θ₂, h₂⟩ := hρ.exists_tubeIsotopic_of_range_subset ζ.isGBundle hη hψ
    (hρO.trans inter_subset_right)
  exact ⟨_, (h₁.symm hφ).trans h₂ hρ⟩

/-- **Uniqueness of closed invariant tubular neighbourhoods (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.2.6, p. 310).** Let the compact Lie group `G` act smoothly on `A`
and `M` and let `f : A → M` be an equivariant smooth embedding with closed image. Any two closed
invariant tubes `φ : D(ξ) → M` and `ψ : D(η) → M` of `f` are equivariantly isotopic, with an
equivariant equivalence `ξ → η` that preserves the inner products. -/
theorem exists_closedTubeIsotopic [FiniteDimensional ℝ F]
    (hξ : IsSmoothGVectorBundle I IA G F ξ) (hη : IsSmoothGVectorBundle I IA G F' η)
    {γ : ContMDiffRiemannianMetric IA ∞ F ξ} {γ' : ContMDiffRiemannianMetric IA ∞ F' η}
    {φ : unitDisc γ → M} {ψ : unitDisc γ' → M}
    (hφ : IsClosedInvariantTube G IA IM f γ φ) (hψ : IsClosedInvariantTube G IA IM f γ' ψ) :
    ∃ θ : SmoothBundleEquiv IA F ξ F' η, (∀ (g : G) p, θ.total (g • p) = g • θ.total p) ∧
      ClosedTubeIsotopic G IA IM f φ ψ θ := by
  obtain ⟨hγ, φ', hφ', hφe⟩ := hφ
  obtain ⟨hγ', ψ', hψ', hψe⟩ := hψ
  obtain ⟨θ, H⟩ := hφ'.exists_tubeIsotopic I f hf hclosed hξ hη hψ'
  obtain ⟨θ', hθ', H'⟩ := H.exists_isMetricEquiv hξ hψ' hγ hγ'
  exact ⟨θ', H'.equivariant hψ', H'.closedTubeIsotopic hθ' hφe hψe⟩

end TopComb
