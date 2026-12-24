module

public import TopComb.TransformationGroups.BundleExercises.FreeBaseEquivalence
public import TopComb.TransformationGroups.BundleExercises.NormalSubgroupFibration
public import TopComb.TransformationGroups.BundleExercises.ProductBundles
public import TopComb.TransformationGroups.BundleExercises.ShrinkableBundles

/-!
# Chapter I, Section 8: exercises on universal bundles

Exercises of (8.22) of Chapter I of T. tom Dieck, *Transformation Groups* (pp. 65–66), on universal
`(Γ, α, G)`-bundles.

* `exercise_I_8_22_2_maps`, `exercise_I_8_22_2_join`: bundles whose associated maps over the orbits
  `Γ/Λ` are `Γ`-shrinkable;
* `exercise_I_8_22_9_i`: numerable `(Γ, G)`-bundles over a free `Γ`-space;
* `exercise_I_8_22_10`: `B(Γ, G₁) × B(Γ, G₂)` as a model for `B(Γ, G₁ × G₂)`;
* `exercise_I_8_22_12`: the fibration `BH → BG → B(G/H)` for a normal subgroup `H`.

A `(Γ, G)`-bundle is a `(Γ, α, G)`-bundle for the trivial homomorphism `α`.
-/

public section

noncomputable section

open Set Topology MulAction TopComb TopComb.MilnorJoin TopComb.TwistedBundle SemidirectProduct

namespace TomDieck

universe uΓ uG u v

section Shrinkable

variable {Γ G E B : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  [IsTopologicalGroup Γ] [IsTopologicalGroup G] {α : Γ →* MulAut G} [TopologicalSpace E]
  [TopologicalSpace B] [MulAction G E] [MulAction Γ E] [MulAction Γ B] {p : E → B}

/-- **Exercise I.(8.22) 2** (p. 65). Let `p : E → B` be a `(Γ, α, G)`-bundle such that for each
local object `q : X → Γ/Λ` the associated map `q' : (X × E)/G → Γ/Λ` is `Γ`-shrinkable. Then each
numerable `(Γ, α, G)`-bundle admits a bundle map into `p`, and any two such bundle maps are
homotopic. If `p` is also numerable, then it is universal. -/
theorem exercise_I_8_22_2_maps (h : IsTwistedBundle α p) (hs : h.IsLocallyShrinkable) :
    (∀ (Y C : Type*) [TopologicalSpace Y] [TopologicalSpace C] [MulAction G Y] [MulAction Γ Y]
      [MulAction Γ C] (q : Y → C) (hq : IsTwistedBundle α q), hq.IsNumerable →
        Nonempty (TwistedBundleMap Γ G q p) ∧ ∀ φ ψ : TwistedBundleMap Γ G q p, φ.Homotopic ψ) ∧
      (h.IsNumerable → h.IsUniversal) :=
  ⟨fun _ _ _ _ _ _ _ _ hq hn => hs.nonempty_bundleMap_and_homotopic hq hn,
    fun hn => h.isUniversal_iff_isLocallyShrinkable.2 ⟨hn, hs⟩⟩

/-- **Exercise I.(8.22) 2, the bundle (8.11)** (p. 65). For the bundle
`E(Γ, α, G) → B(Γ, α, G)` the maps `q'` are `Γ`-shrinkable. -/
theorem exercise_I_8_22_2_join (hα : Continuous fun z : Γ × G => α z.1 z.2) :
    letI := leftAction α (JoinTotal α)
    letI := rightAction α (JoinTotal α)
    letI := joinBaseAction α
    (joinTwisted hα).IsLocallyShrinkable := by
  let := leftAction α (JoinTotal α)
  let := rightAction α (JoinTotal α)
  let := joinBaseAction α
  exact ((joinTwisted hα).isUniversal_iff_isLocallyShrinkable.1 (isUniversal_joinProj hα)).2

end Shrinkable

/-- **Exercise I.(8.22) 9 (i)** (p. 66). Let `Γ` be a compact Lie group and `B` a free `Γ`-space
such that `B → B/Γ` is a numerable bundle. Then `(E → B) ↦ (E/Γ → B/Γ)` is an equivalence between
the category of numerable `(Γ, G)`-bundles over `B` and the category of numerable principal
`G`-bundles over `B/Γ`. The group `G` is Hausdorff. -/
theorem exercise_I_8_22_9_i {Γ : Type uΓ} {G : Type uG} [Group Γ] [Group G] [TopologicalSpace Γ]
    [TopologicalSpace G] [IsTopologicalGroup Γ] [IsTopologicalGroup G] [CompactSpace Γ] [T2Space G]
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) {B : Type v} [TopologicalSpace B]
    [MulAction Γ B] [ContinuousSMul Γ B] (hB : IsNumerablePrincipal Γ B) :
    (EquivariantPrincipalBundle.orbitBundleFunctor.{uΓ, uG, max u v, v}
      (G := G) hB).IsEquivalence :=
  EquivariantPrincipalBundle.isEquivalence_orbitBundleFunctor hΓ hB

/-- **Exercise I.(8.22) 10** (p. 66). `B(Γ, G₁) × B(Γ, G₂)` is a model for `B(Γ, G₁ × G₂)`: for
compact Lie groups `Γ`, `G₁`, `G₂`, the product of universal bundles `E₁ → B₁` and `E₂ → B₂`, with
the diagonal action of `Γ`, is a universal `(Γ, G₁ × G₂)`-bundle. -/
theorem exercise_I_8_22_10 {Γ G₁ G₂ E₁ B₁ E₂ B₂ : Type*} [Group Γ] [Group G₁] [Group G₂]
    [TopologicalSpace Γ] [TopologicalSpace G₁] [TopologicalSpace G₂] [IsTopologicalGroup Γ]
    [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] [CompactSpace Γ] [CompactSpace G₁]
    [CompactSpace G₂] (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG₁ : TopologicalGroup.IsFiniteDimRealLieGroup G₁)
    (hG₂ : TopologicalGroup.IsFiniteDimRealLieGroup G₂) [TopologicalSpace E₁] [TopologicalSpace B₁]
    [TopologicalSpace E₂] [TopologicalSpace B₂] [MulAction G₁ E₁] [MulAction Γ E₁] [MulAction Γ B₁]
    [MulAction G₂ E₂] [MulAction Γ E₂] [MulAction Γ B₂] {p₁ : E₁ → B₁} {p₂ : E₂ → B₂}
    {h₁ : IsTwistedBundle (1 : Γ →* MulAut G₁) p₁} {h₂ : IsTwistedBundle (1 : Γ →* MulAut G₂) p₂}
    (hu₁ : h₁.IsUniversal) (hu₂ : h₂.IsUniversal) :
    letI := componentwiseAction G₁ G₂ E₁ E₂
    ∃ h : IsTwistedBundle (1 : Γ →* MulAut (G₁ × G₂)) (Prod.map p₁ p₂), h.IsUniversal :=
  exists_isUniversal_prod hΓ hG₁ hG₂ hu₁ hu₂

/-- **Exercise I.(8.22) 12** (p. 66), for principal bundles. Let `H` be a normal subgroup of `G`,
let `X` be a universal principal `G/H`-space (the book's `E(G/H)`) and `E` a universal principal
`G`-space (`EG`).

* `X × E` with the diagonal action is a universal principal `G`-space, so `(X × E)/G` is a model for
  `BG`;
* the map `(X × E)/G → X/(G/H)`, that is `BG → B(G/H)`, is a fibre bundle with fibre `E/H` and
  structure group `G/H`, and it is covered by the projection `X × E → X`, which is equivariant along
  `G → G/H`;
* if `G → G/H` is numerable, `E → E/H` is a universal principal `H`-bundle, so `E/H` is a model for
  `BH`. For `x₀ ∈ X` the map `H y ↦ [x₀, y]` is an embedding of `E/H` onto the fibre over the orbit
  of `x₀`; it is covered by the map `y ↦ (x₀, y)`, which is equivariant along `H → G`. -/
theorem exercise_I_8_22_12 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Subgroup G} [H.Normal] {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [MulAction (G ⧸ H) X] [ContinuousSMul (G ⧸ H) X] [MulAction G E] [ContinuousSMul G E]
    (hX : IsUniversalPrincipal (G ⧸ H) X) (hE : IsUniversalPrincipal G E) :
    letI := quotientProdAction H X E
    IsUniversalPrincipal G (X × E) ∧
      ((∃ Φ, IsStructureBundle (fun (f : orbitRel.Quotient H E) (q : G ⧸ H) => q⁻¹ • f)
          (quotientProdProj H X E) Φ) ∧
        (∀ (g : G) (z : X × E), (g • z).1 = (g : G ⧸ H) • z.1) ∧
          ∀ z : X × E, quotientProdProj H X E (quotientProdMk H z) = Quotient.mk _ z.1) ∧
      ((letI := cosetRightAction H; IsNumerablePrincipal H G) → IsUniversalPrincipal H E) ∧
      ∀ x₀ : X, IsEmbedding (quotientProdInclusion H E x₀) ∧
        range (quotientProdInclusion H E x₀) = quotientProdProj H X E ⁻¹' {Quotient.mk _ x₀} ∧
        (∀ (h : H) (y : E), ((x₀, h • y) : X × E) = (h : G) • ((x₀, y) : X × E)) ∧
          ∀ y : E, quotientProdInclusion H E x₀ (Quotient.mk _ y) = quotientProdMk H (x₀, y) := by
  let := quotientProdAction H X E
  have hc := hasEquivariantCharts_of_numerable hX.1
  refine ⟨isUniversalPrincipal_quotientProd (isUniversalPrincipal_iff.1 hX).2 hE,
    ⟨isStructureBundle_quotientProd hc, fun _ _ => rfl, fun _ => rfl⟩,
    fun hG => hE.restrictSubgroup (isNumerablePrincipal_coset_iff.1 hG),
    fun x₀ => ⟨isEmbedding_quotientProdInclusion hc x₀, range_quotientProdInclusion x₀,
      fun h y => Prod.ext ?_ rfl, fun _ => rfl⟩⟩
  change x₀ = ((h : G) : G ⧸ H) • x₀
  rw [(QuotientGroup.eq_one_iff (h : G)).2 h.2, one_smul]

end TomDieck
