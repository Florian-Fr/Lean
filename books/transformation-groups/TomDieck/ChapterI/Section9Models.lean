module

public import TopComb.TransformationGroups.QuotientGroupBundles.TrivialRepresentations
public import TopComb.TransformationGroups.SmoothBundleCharts.HomogeneousCore

/-!
# Chapter I, Section 9: models

Two statements of p. 70 of T. tom Dieck, *Transformation Groups*. `G` is a compact Lie group and `H`
a closed subgroup.

* `homogeneousBundle_I_9_isSmoothBundle`: for a representation `V` of `H` the projection
  `G ×_H V → G/H` is a differentiable `G`-vector bundle. It has smooth local trivializations, and
  its total space is the smooth manifold `G ×_H V` of Section 5;
* `fixedPointFactor_I_9_model`: for `H` normal in `G`, the first factor `Z` in the splitting of the
  subspace `X_j` of the fixed point set `B(G, U(n))^H` is a classifying space `B(G/H, U(j₀))`;
* `fixedPointFactor_I_9_equiv`: the subspace `X_j` is `G`-homotopy equivalent to
  `B(G/H, U(j₀)) × Y`, for every model of the classifying space.

`B(G/H, U(j₀))` is the base of a universal `(G/H, U(j₀))`-bundle, and `G` acts on it through `G/H`.
In the book the factor is written as `BU(j₀)` with trivial action; for `H = G` this is the same.
-/

public section

noncomputable section

open Bundle Set Topology MulAction TopComb Manifold Module TauCeti TwistedProduct

open scoped ContDiff Manifold

namespace TomDieck

/-! ### The bundle `G ×_H V → G/H` -/

/-- **`G ×_H V → G/H` is a differentiable `G`-vector bundle** (p. 70). Let `H` be a closed subgroup
of the compact Lie group `G` and `V` a finite-dimensional representation of `H`. There are a smooth
vector bundle `ξ` over `G/H` with fibre `V`, a smooth action of `G` on its total space by linear
maps between the fibres, and an equivariant diffeomorphism `Φ` of the manifold `G ×_H V` with the
total space, over `G/H`, such that `v ↦ Φ [g, v]` is a linear isomorphism of `V` with the fibre over
`gH`. The bundle is given by smooth transition functions on open sets which cover `G/H`. -/
theorem homogeneousBundle_I_9_isSmoothBundle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
    [I.Boundaryless] {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
    [T2Space G] [CompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction H V] [SMulCommClass H ℝ V] [ContinuousSMul H V] :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    letI := smoothChartedSpace I (isSmoothSubgroupAction_linear I hH V)
    ∃ (ξ : VectorBundleCore ℝ (G ⧸ H) V (G ⧸ H)) (_ : MulAction G (TotalSpace V ξ.Fiber)),
      ContMDiffVectorBundle ∞ V ξ.Fiber 𝓘(ℝ, Subgroup.QuotientModelSpace I H) ∧
      IsSmoothEquivariantVectorBundle I 𝓘(ℝ, Subgroup.QuotientModelSpace I H) V ξ.Fiber G ∧
      ∃ Φ : TwistedProduct H V ≃ₘ^∞⟮𝓘(ℝ, SmoothModelSpace I H V),
          𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, V)⟯ TotalSpace V ξ.Fiber,
        (∀ (g : G) (z), Φ (g • z) = g • Φ z) ∧ (∀ z, (Φ z).proj = twistedProj z) ∧
          ∀ g : G, ∃ L : V ≃ₗ[ℝ] ξ.Fiber (g : G ⧸ H),
            ∀ v : V, Φ (TwistedProduct.mk g v) = ⟨(g : G ⧸ H), L v⟩ := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  let _ := smoothChartedSpace I (isSmoothSubgroupAction_linear I hH V)
  obtain ⟨c⟩ := nonempty_cosetSections I hH
  have := c.isContMDiff_core V
  let _ := c.action (V := V)
  refine ⟨c.core V, c.action, inferInstance, c.isSmoothEquivariantVectorBundle,
    c.twistedProductDiffeomorph, fun g z ↦ ?_, fun z ↦ ?_,
    fun g ↦ ⟨c.fibreAt g, c.twistedProductDiffeomorph_mk g⟩⟩
  · obtain ⟨g', v, rfl⟩ := mk_surjective z
    rw [TwistedProduct.smul_mk, c.twistedProductDiffeomorph_mk, c.twistedProductDiffeomorph_mk]
    exact (c.smul_point g g' v).symm
  · obtain ⟨g, v, rfl⟩ := mk_surjective z
    rw [c.twistedProductDiffeomorph_mk, TwistedProduct.twistedProj_mk]
    rfl

/-! ### The first factor in the splitting of the fixed point set -/

section ClassifyingSpaces

universe t

open EquivariantVectorBundle TwistedBundle Matrix

variable {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G} [H.Normal]
  (hH : IsClosed (H : Set G)) {j₀ : ℕ}

include hG hH

/-- **The first factor `Z` is a model of `B(G/H, U(j₀))`** (p. 70). Let `H` be a closed normal
subgroup of the compact Lie group `G`, let `P₁ → B₁` be a universal `(G, U(j₀))`-bundle and let
`Z ⊆ B₁^H` be the subspace of the points over which `H` acts trivially on the fibres of the
universal vector bundle. The group `G/H` acts on `Z` and on the part of `P₁` over `Z`, and this
part is a universal `(G/H, U(j₀))`-bundle with base `Z`. -/
theorem fixedPointFactor_I_9_model {P₁ B₁ : Type t} [TopologicalSpace P₁]
    [MulAction (unitaryGroup (Fin j₀) ℂ) P₁] [MulAction G P₁] [TopologicalSpace B₁]
    [MulAction G B₁] {p₁ : P₁ → B₁}
    {h₁ : IsTwistedBundle (1 : G →* MulAut (unitaryGroup (Fin j₀) ℂ)) p₁} (hu₁ : h₁.IsUniversal) :
    letI Z := classSubspace h₁.unitaryBundle (trivialClass H)
    letI := fixedPartBaseAction (Λ := H) h₁ h₁.proj_mem_trivialClass_iff
    letI := fixedPartAction (Λ := H) h₁ h₁.proj_mem_trivialClass_iff
    letI := fixedPartStructureAction h₁ Z
    (∀ (g : G) (z : Z), (g : G ⧸ H) • z = g • z) ∧
      ∃ h' : IsTwistedBundle (1 : (G ⧸ H) →* MulAut (unitaryGroup (Fin j₀) ℂ))
        (fixedPartProj h₁ Z), h'.IsUniversal :=
  ⟨fun _ _ ↦ rfl, hu₁.exists_isUniversal_trivialClass hG hH⟩

/-- **The splitting of `X_j` with an arbitrary model of the first factor** (p. 70). Let `H` be a
closed normal subgroup of the compact Lie group `G`, `τ` an `n`-dimensional complex `H`-module,
`j₀` the dimension of its trivial summand and `j₀ + l = n`. Let `B`, `B₂` and `B'` be the bases of
universal bundles for `(G, U(n))`, `(G, U(l))` and `(G/H, U(j₀))`. The part `X_τ` of `B^H` which
belongs to the conjugates of `τ` is `G`-homotopy equivalent to `B' × Y`, where `G` acts on `B'`
through `G/H` and `Y ⊆ B₂^H` belongs to the complements of the trivial summand. -/
theorem fixedPointFactor_I_9_equiv {n l : ℕ} {P B P₂ B₂ : Type t} [TopologicalSpace P]
    [MulAction (unitaryGroup (Fin n) ℂ) P] [MulAction G P] [TopologicalSpace B] [MulAction G B]
    [ContinuousSMul G B] {p : P → B}
    {h : IsTwistedBundle (1 : G →* MulAut (unitaryGroup (Fin n) ℂ)) p} [TopologicalSpace P₂]
    [MulAction (unitaryGroup (Fin l) ℂ) P₂] [MulAction G P₂] [TopologicalSpace B₂] [MulAction G B₂]
    [ContinuousSMul G B₂] {p₂ : P₂ → B₂}
    {h₂ : IsTwistedBundle (1 : G →* MulAut (unitaryGroup (Fin l) ℂ)) p₂}
    {P' B' : Type*} [TopologicalSpace P'] [MulAction (unitaryGroup (Fin j₀) ℂ) P']
    [MulAction (G ⧸ H) P'] [TopologicalSpace B'] [MulAction (G ⧸ H) B'] {p' : P' → B'}
    {h' : IsTwistedBundle (1 : (G ⧸ H) →* MulAut (unitaryGroup (Fin j₀) ℂ)) p'}
    (hu : h.IsUniversal) (hu₂ : h₂.IsUniversal) (hu' : h'.IsUniversal)
    (τ : Representation ℂ H (Fin n → ℂ)) (hτ : finrank ℂ τ.invariants = j₀) (hl : j₀ + l = n) :
    letI := MulAction.compHom B' (QuotientGroup.mk' H)
    Nonempty (EquivariantHomotopyEquiv G (classSubspace h.unitaryBundle (conjugateClass τ))
      (B' × classSubspace h₂.unitaryBundle (complementClass j₀ τ))) := by
  let α : G →* MulAut (unitaryGroup (Fin j₀) ℂ) := 1
  let := leftAction α (JoinTotal α)
  let := rightAction α (JoinTotal α)
  let := joinBaseAction α
  have hα : Continuous fun z : G × unitaryGroup (Fin j₀) ℂ ↦ α z.1 z.2 := continuous_snd
  have hu₁ := isUniversal_joinProj hα
  have := (joinTwisted hα).continuous_base
  let := MulAction.compHom B' (QuotientGroup.mk' H)
  obtain ⟨e₁⟩ := hu.nonempty_classSubspace_equiv_prod hu₁ hu₂ hG hH τ hτ hl
  obtain ⟨e₂⟩ := hu₁.nonempty_trivialClass_prod_equiv hG hH hu'
    (classSubspace h₂.unitaryBundle (complementClass j₀ τ))
  exact ⟨e₁.trans e₂⟩

end ClassifyingSpaces

end TomDieck
