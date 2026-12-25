module

public import TopComb.CircleBoundaryIndex.CollarCohomology
public import TopComb.CircleBoundaryIndex.InteriorManifold
public import TopComb.CircleBoundaryIndex.FramedGluing
public import TopComb.FramedManifolds.TopClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import Mathlib.Geometry.Manifold.SmoothEmbedding

@[expose] public section

/-!
# Fillings of a circle action

* `TopComb.IsParallelizable`: parallelizable manifolds, possibly with boundary;
* `TopComb.FramedManifolds.IsRelFundamentalClass`: orientations of a compact manifold with boundary
  as classes in `H_{m+1}(W, ∂W; ℤ)`;
* `TopComb.FramedManifolds.IsCircleFilling`: compact oriented smooth circle manifolds with a given
  oriented equivariant boundary;
* `TopComb.FramedManifolds.fillingIndex`: the index `τ(W)`;
* `TopComb.FramedManifolds.exists_closed_of_fillings`: the closed manifold `Y = W ∪ W'` with the
  index `τ(W) - τ(W')`, which has a framing outside of one point if `W` and `W'` are parallelizable.
-/

noncomputable section

open Set Metric Module Function CategoryTheory TauCeti Manifold Topology
open TopComb.SimplexCochains

open scoped ContDiff Manifold

namespace TopComb

/-- **Parallelizable manifolds**: the tangent bundle is trivial. The manifold may have a
boundary. -/
def IsParallelizable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] : Prop :=
  ∃ θ : ∀ x : M, TangentSpace I x →ₗ[ℝ] E, (∀ x, Bijective (θ x)) ∧
    Continuous fun v : TangentBundle I M => θ v.1 v.2

/-- A trivialization of the tangent bundle is a framing. -/
theorem IsParallelizable.hasFraming {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (h : IsParallelizable I M) (V : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] : HasFraming I M V (E × V) := by
  obtain ⟨θ, hb, hθ⟩ := h
  exact ⟨fun x ↦ LinearMap.prodMap (θ x) .id, fun x ↦ (hb x).prodMap bijective_id,
    (hθ.comp continuous_fst).prodMk continuous_snd⟩

namespace FramedManifolds

variable {m : ℕ} {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) S]
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]

theorem mapsTo_boundary_compl_singleton {x : W} (hx : x ∈ (𝓡∂ (m + 1)).interior W) :
    MapsTo (𝟙 (TopCat.of W)) ((𝓡∂ (m + 1)).boundary W) ({x}ᶜ : Set W) := fun y hy hyx =>
  Set.disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ (m + 1)) (M := W)) hx
    (show x ∈ _ from (show y = x from hyx) ▸ hy)

/-- **Fundamental classes of a compact manifold with boundary**: `w ∈ H_{m+1}(W, ∂W; ℤ)` is a
fundamental class (an orientation of `W`) if it restricts to a generator of
`H_{m+1}(W, W ∖ {x}; ℤ)` at each interior point `x`. -/
def IsRelFundamentalClass (w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)) : Prop :=
  ∀ (x : W) (hx : x ∈ (𝓡∂ (m + 1)).interior W), IsLocalOrientation x (m + 1)
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of W))
      (mapsTo_boundary_compl_singleton hx)) (ModuleCat.of ℤ (ULift.{0} ℤ)) (m + 1) w)

/-- **An oriented equivariant filling** `(W, i, w)` of a closed oriented circle manifold `S`: `W` is
a compact smooth manifold with a smooth circle action, `i : S → W` is an equivariant smooth
embedding onto `∂W`, and the orientation of `W` is given by a fundamental class `w` of `(W, ∂W)`.
The equation `∂w = i_*[S]` says that `∂W = S` as oriented manifolds, up to the convention for the
connecting homomorphism `∂`. The convention is the same for all fillings, so that it does not
matter for the comparison of two fillings of `S`. -/
structure IsCircleFilling [MulAction Circle S] [MulAction Circle W]
    (o : HomologicalOrientation S (EuclideanSpace ℝ (Fin m)) m) (i : S → W)
    (w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)) : Prop where
  isSmoothEmbedding : IsSmoothEmbedding (𝓡 m) (𝓡∂ (m + 1)) ∞ i
  range_eq : range i = (𝓡∂ (m + 1)).boundary W
  map_smul : ∀ (g : Circle) (x : S), i (g • x) = g • i x
  isRelFundamentalClass : IsRelFundamentalClass w
  boundary_eq : (TopPair.ofSubset (X := TopCat.of W) ((𝓡∂ (m + 1)).boundary W)).singularHomologyδ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (m + 1) m rfl w =
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (⟨fun x => ⟨i x, range_eq ▸ mem_range_self x⟩,
          (isSmoothEmbedding.isEmbedding.continuous).subtype_mk _⟩ :
            C(S, (𝓡∂ (m + 1)).boundary W)))
      (o.fundamentalClass (by simp))

/-- **The index** `τ(W)` of a compact oriented manifold with boundary of dimension `4n`: the index
of the form `(a, b) ↦ ⟨a ∪ b, w⟩` on `H²ⁿ(W, ∂W; ℝ)`. -/
def fillingIndex {n : ℕ} (h : m + 1 = 4 * n)
    (w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)) : ℤ :=
  pairIndex ((𝓡∂ (m + 1)).boundary W) (m := 2 * n) (by omega) (pairEval w)

/-- **The functional of a class of `(W, ∂W)` on the interior** `X = W ∖ ∂W`. -/
theorem _root_.TopComb.ClosedCollar.exists_functional {W S X : Type} [TopologicalSpace W]
    [TopologicalSpace S] [TopologicalSpace X] [CompactSpace W] [Nonempty X] (c : ClosedCollar W S)
    {e : X → W} (he : IsOpenEmbedding e) (hr : range e = {x | 0 < c.dist x}) {A : Set W}
    (hA : c.boundary = A) {d n : ℕ} (h : d + d = n + 1) (w : PairHomology W A (n + 1))
    (i : C(S, A)) (hi : ∀ y, c.incl y = (i y : W)) (u : AbsHomology S n)
    (hw : (TopPair.ofSubset (X := TopCat.of W) A).singularHomologyδ intObj (n + 1) n rfl w =
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom i)) intObj n u) :
    ∃ ν : PairH ℝ X (c.interior he hr).collarSet (n + 1) →ₗ[ℝ] ℝ,
      HasBoundaryValue ν (c.interior he hr).slice (fun φ ↦ cycleValue φ u) ∧
      pairIndex (c.interior he hr).collarSet h ν = pairIndex A h (pairEval w) := by
  subst hA
  refine ⟨pairEval w ∘ₗ pairPull (c.squeeze he hr) (c.mapsTo_squeeze he hr) (n + 1), ?_,
    pairIndex_comp_pairPull h _ _ (c.bijective_pairPull_squeeze he hr d) _⟩
  have h1 := (hasBoundaryValue_pairEval (k := ℝ) i hw).comp_pairPull (c.squeeze he hr)
    (c.mapsTo_squeeze he hr)
  have h2 : (c.squeeze he hr).comp ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(c.boundary, W)).comp i) = (c.interior he hr).slice := ContinuousMap.ext fun y ↦
    (congrArg _ (hi y).symm).trans (c.squeeze_incl he hr y)
  rwa [h2] at h1

section Interior

variable [IsManifold (𝓡 m) ∞ S] [MulAction Circle S] [ContMDiffSMul (𝓡 1) (𝓡 m) ∞ Circle S]
  [T2Space W] [CompactSpace W] [IsManifold (𝓡∂ (m + 1)) ∞ W] [MulAction Circle W]
  [ContMDiffSMul (𝓡 1) (𝓡∂ (m + 1)) ∞ Circle W] [Nonempty S]

/-- **The interior of a filling** is a smooth circle manifold with an equivariant collar; it has the
index of the filling with respect to a functional with the boundary value `⟨·, [S]⟩`. The collar can
be made shorter. -/
theorem IsCircleFilling.exists_interior {n : ℕ} (hm : m + 1 = 4 * n)
    {o : HomologicalOrientation S (EuclideanSpace ℝ (Fin m)) m} {i : S → W}
    {w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)} (hW : IsCircleFilling o i w) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X)
      (_ : MulAction Circle X) (e : X → W) (ε₀ : ℝ), 0 < ε₀ ∧ Nonempty X ∧ T2Space X ∧
      IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ X ∧
      ContMDiffSMul (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ Circle X ∧
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡∂ (m + 1)) ∞ e ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ c : OpenCollar X S, c.size = ε ∧
        c.IsSmooth (E := EuclideanSpace ℝ (Fin (m + 1))) (𝓡 m) ∧ c.IsEquivariant Circle ∧
        ∃ ν : PairH ℝ X c.collarSet (m + 1) →ₗ[ℝ] ℝ,
          HasBoundaryValue ν c.slice (fun φ ↦ cycleValue φ (o.fundamentalClass (by simp))) ∧
          pairIndex c.collarSet (m := 2 * n) (by omega) ν = fillingIndex hm w := by
  obtain ⟨X, _, _, _, _, e, c, he, hr, hM, hG, hd, -, hi, hb, hc⟩ := exists_interiorManifold (𝓡 1)
    (.of_isSmoothEmbedding hW.isSmoothEmbedding) hW.range_eq hW.map_smul
  refine ⟨X, _, _, _, e, c.size, c.size_pos, inferInstance, he.isEmbedding.t2Space, hM, hG, hd,
    fun ε hε hε' ↦ ?_⟩
  let c' := c.shrink hε hε'
  have hb' : c'.boundary = (𝓡∂ (m + 1)).boundary W := hb
  refine ⟨c'.interior he hr, rfl, (hc ε hε hε').1, (hc ε hε hε').2, ?_⟩
  exact c'.exists_functional he hr hb' _ w ⟨fun x => ⟨i x, hW.range_eq ▸ mem_range_self x⟩,
    hW.isSmoothEmbedding.isEmbedding.continuous.subtype_mk _⟩ (fun y ↦ hi y) _ hW.boundary_eq

/-- **The union of two fillings.** Let `(W, i, w)` and `(W', i', w')` be parallelizable fillings of
a circle manifold `S` of dimension `4n - 1` with `H²ⁿ⁻¹(S; ℝ) = H²ⁿ(S; ℝ) = 0`, and let
`S ∖ p` be contractible. There are a closed smooth circle manifold `Y`, an equivariant injective
map `σ : S → Y` and a functional `μ` on `H⁴ⁿ(Y; ℝ)` such that `Y ∖ σ(p)` has a framing and the index
of `Y` with respect to `μ` is `τ(W) - τ(W')`. -/
theorem exists_closed_of_fillings {n : ℕ} (hm : m + 1 = 4 * n)
    {o : HomologicalOrientation S (EuclideanSpace ℝ (Fin m)) m}
    (S₁ : Subsingleton (AbsH ℝ S (2 * n - 1))) (S₂ : Subsingleton (AbsH ℝ S (2 * n)))
    (p : S) [ContractibleSpace ({p}ᶜ : Set S)]
    {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace (m + 1)) W']
    [T2Space W'] [CompactSpace W'] [IsManifold (𝓡∂ (m + 1)) ∞ W'] [MulAction Circle W']
    [ContMDiffSMul (𝓡 1) (𝓡∂ (m + 1)) ∞ Circle W']
    {i : S → W} {w} (hW : IsCircleFilling o i w) {i' : S → W'} {w'} (hW' : IsCircleFilling o i' w')
    (hT : haveI : IsManifold (𝓡∂ (m + 1)) 1 W := .of_le (n := ∞) (by simp)
      IsParallelizable (𝓡∂ (m + 1)) W)
    (hT' : haveI : IsManifold (𝓡∂ (m + 1)) 1 W' := .of_le (n := ∞) (by simp)
      IsParallelizable (𝓡∂ (m + 1)) W')
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) Y)
      (_ : MulAction Circle Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ Y)
      (_ : ContMDiffSMul (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ Circle Y)
      (σ : C(S, Y)) (μ : AbsH ℝ Y (m + 1) →ₗ[ℝ] ℝ), Injective σ ∧
      (∀ (g : Circle) y, σ (g • y) = g • σ y) ∧
      (∀ U : TopologicalSpace.Opens Y, (U : Set Y) = {σ p}ᶜ →
        HasFraming 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) U V
          (EuclideanSpace ℝ (Fin (m + 1)) × V)) ∧
      cupIndex (m := 2 * n) (by omega) μ = fillingIndex hm w - fillingIndex hm w' := by
  have : IsManifold (𝓡∂ (m + 1)) 1 W := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ (m + 1)) 1 W' := .of_le (n := ∞) (by simp)
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin m)) S
  obtain ⟨X₁, _, _, _, e₁, ε₁, hε₁, _, _, _, _, hd₁, hX₁⟩ := hW.exists_interior hm
  obtain ⟨X₂, _, _, _, e₂, ε₂, hε₂, _, _, _, _, hd₂, hX₂⟩ := hW'.exists_interior hm
  obtain ⟨c₁, h₁, hs₁, hG₁, ν₁, hb₁, hν₁⟩ := hX₁ _ (lt_min hε₁ hε₂) (min_le_left _ _)
  obtain ⟨c₂, h₂, hs₂, hG₂, ν₂, hb₂, hν₂⟩ := hX₂ _ (lt_min hε₁ hε₂) (min_le_right _ _)
  obtain ⟨Y, _, _, _, s₁, s₂, _, _, _, _, o₁, o₂, d₁, d₂, a₁, a₂, hc, hs⟩ :=
    OpenCollar.exists_gluing (𝓡 1) c₁ c₂ (h₁.trans h₂.symm) hs₁ hs₂ hG₁ hG₂
  have := finiteDimensional_absH ℝ Y (EuclideanSpace ℝ (Fin (m + 1))) (2 * n)
  obtain ⟨μ, hμ⟩ := OpenCollar.exists_cupIndex_eq_add o₁ o₂ hc hs (i := 2 * n - 1) (m := 2 * n)
    (n := m) (by omega) (by omega) S₁ S₂ hb₁ hb₂.neg fun φ _ ↦ add_neg_cancel _
  refine ⟨Y, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
    (⟨s₁, o₁.continuous⟩ : C(X₁, Y)).comp c₁.slice, μ, ?_, ?_, ?_, ?_⟩
  · intro y y' hy
    have h1 := congrArg c₁.proj (o₁.injective hy)
    have h2 : ∀ y, c₁.proj (c₁.slice y) = y := fun y ↦
      c₁.proj_param _ _ (half_pos c₁.size_pos) (half_lt_self c₁.size_pos)
    rwa [h2, h2] at h1
  · intro g y
    exact (congrArg s₁ (hG₁.smul_param g y (half_pos c₁.size_pos)
      (half_lt_self c₁.size_pos)).symm).trans (a₁ g _)
  · intro U hU
    exact OpenCollar.hasFraming_compl_point o₁ o₂ d₁ d₂ hc hs
      ((hT.hasFraming V).of_isLocalDiffeomorph hd₁) ((hT'.hasFraming V).of_isLocalDiffeomorph hd₂)
      p U hU
  · rw [hμ, hν₁, pairIndex_neg, hν₂, sub_eq_add_neg]

end Interior

end FramedManifolds

end TopComb
