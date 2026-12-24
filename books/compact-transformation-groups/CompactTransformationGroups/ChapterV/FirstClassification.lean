module

public import TopComb.TransformationGroups.FirstClassification

/-!
# The First Classification Theorem: Section V.5

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Theorem V.5.1 (p. 249): the `G`-spaces over a space `X` with a collar of its boundary `B`, with
orbit type `G/K` over `B` and `G/H` over `X - B`, are the spaces `W(ρ, σ, ψ)`, and two of these
are equivalent over `X` exactly when `ψ` and `ψ'` lie in one orbit of the action `Θ₀`.

Encodings, as in `CompactTransformationGroups/ChapterV/TubeTheorem.lean`: a `G`-space over `X` is
`TopComb.SpaceOver τ W`, the collar is `c : TopComb.BoundaryCollar B X` with `X₁ = c.regular`, the
regular bundle `ρ` is a `G`-space `E` over `X₁` and the singular bundle `σ` a `G`-space `F` over
`B`, `E(ρ|B₁)` is `TopComb.topPart c s₁` and `W(ρ, σ, ψ)` is `TopComb.glueSpaceOver hψ hτ`. The
parts of a `G`-space `W` over `X₁` and over `B` are `s.restrict c.regular` and `s.singularPart c`;
"`W` has regular bundle `ρ` and singular bundle `σ`" reads as equivalences of these with `E` over
`X₁` and with `F` over `B`. The set `π₀Γ(μ)` of the book is read as equivariant maps
`ψ : E(ρ|B₁) → F` over `B` up to equivariant homotopy over `B`, and the orbits of `Θ₀` are spelled
out: there are self-equivalences `μ` of `E` over `X₁` and `θ` of `F` over `B` with `ψ' ∘ μ|`
equivariantly homotopic over `B` to `θ ∘ ψ`. The book composes maps left to right and writes these
as `μ'ψ'` and `ψθ` (p. 248).
-/

@[expose] public section

open Set MulAction TopComb Topology TauCeti TauCeti.MappingCylinder unitInterval

namespace CompactTransformationGroups

variable {G : Type*} [Group G] [TopologicalSpace G] {B X : Type*} [TopologicalSpace B]
  [TopologicalSpace X] {c : BoundaryCollar B X} {τ : X → OrbitType G}
  {E F : Type*} [TopologicalSpace E] [MulAction G E] [TopologicalSpace F] [MulAction G F]
  [ContinuousSMul G E] [ContinuousSMul G F] [T2Space E] [T2Space F]
  {s₁ : SpaceOver (fun x : c.regular => τ x) E} {s₀ : SpaceOver (fun b => τ (c.onI (b, 0))) F}

/-- **Theorem V.5.1, existence** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.5.1 (p. 249)). Let `G` be a compact Lie group and `X` a hereditarily paracompact space
with a collar `c` of its connected boundary `B`, with orbit type `G/K` over `B` and `G/H` over
`X - B`. Then every Hausdorff `G`-space `W` over `X` with regular bundle `ρ` and singular bundle
`σ` is equivalent over `X` to `W(ρ, σ, ψ)` for some equivariant map `ψ : E(ρ|B₁) → F` over `B`. -/
theorem theorem_V_5_1_surjective [CompactSpace G] [ConnectedSpace B]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : HereditarilyParacompact X)
    {K H : Subgroup G} (hK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)
    (hH : ∀ x ∉ range c.bottom, τ x = OrbitType.mk H)
    {W : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
    (s : SpaceOver τ W) (hreg : (s.restrict c.regular).Equivalent s₁)
    (hsing : (s.singularPart c).Equivalent s₀) :
    ∃ (ψ : EquivariantMap G (topPart c s₁) F) (hψ : ∀ a, c.onI (s₀.proj (ψ a), 1) = s₁.proj a),
      (glueSpaceOver hψ (BoundaryCollar.orbitStructure_collar_eq hH)).Equivalent s :=
  have := hG.isTopologicalGroup
  exists_glueSpaceOver_equivalent hG hX hK hH hreg hsing

/-- **Theorem V.5.1, existence, over the components of `B`** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.5.1 (p. 249)). As `theorem_V_5_1_surjective`, for a boundary
`B` with clopen connected pieces `κ⁻¹(i)`, `κ : B → ι` a map to a discrete space, and orbit types
`G/K_{κ(b)}` over `c(b, 0)` and `G/H_{κ(b)}` over `c(b, t)`, `t > 0`. -/
theorem theorem_V_5_1_surjective_pieces [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : HereditarilyParacompact X)
    {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι] {κ : B → ι} (hκ : Continuous κ)
    (hκc : ∀ i, IsPreconnected (κ ⁻¹' {i})) {K H : ι → Subgroup G}
    (hK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk (K (κ b)))
    (hH : ∀ b (t : I), t ≠ 0 → τ (c.onI (b, t)) = OrbitType.mk (H (κ b)))
    {W : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
    (s : SpaceOver τ W) (hreg : (s.restrict c.regular).Equivalent s₁)
    (hsing : (s.singularPart c).Equivalent s₀) :
    ∃ (ψ : EquivariantMap G (topPart c s₁) F) (hψ : ∀ a, c.onI (s₀.proj (ψ a), 1) = s₁.proj a),
      (glueSpaceOver hψ (collar_orbitStructure hH)).Equivalent s :=
  have := hG.isTopologicalGroup
  exists_glueSpaceOver_equivalent_of_pieces hG hX hκ hκc hK hH hreg hsing

/-- **Theorem V.5.1, injectivity** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.5.1 (p. 249)). Let `G` be a compact Lie group and `X` hereditarily paracompact with a
collar `c` of `B`. For equivariant maps `ψ, ψ' : E(ρ|B₁) → F` over `B`, the `G`-spaces
`W(ρ, σ, ψ)` and `W(ρ, σ, ψ')` are equivalent over `X` exactly when `ψ` and `ψ'` lie in one
orbit of `Θ₀`: there are self-equivalences `μ` of `E` over `X₁` and `θ` of `F` over `B` and an
equivariant homotopy over `B` from `ψ' ∘ μ|` to `θ ∘ ψ`. -/
theorem theorem_V_5_1_equivalent_iff [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : HereditarilyParacompact X)
    (hτ : ∀ b (t : I), 0 < t → τ (c.onI (b, t)) = τ (c.onI (b, 1)))
    {ψ ψ' : EquivariantMap G (topPart c s₁) F} (hψ : ∀ a, c.onI (s₀.proj (ψ a), 1) = s₁.proj a)
    (hψ' : ∀ a, c.onI (s₀.proj (ψ' a), 1) = s₁.proj a) :
    (glueSpaceOver hψ hτ).Equivalent (glueSpaceOver hψ' hτ) ↔
      ∃ (μ : EquivariantHomeomorph G E E) (hμ : ∀ e, s₁.proj (μ e) = s₁.proj e)
        (θ : EquivariantHomeomorph G F F) (_ : ∀ y, s₀.proj (θ y) = s₀.proj y)
        (Γ : EquivariantHomotopy (ψ'.comp (topPartMap μ.toEquivariantMap hμ))
          (θ.toEquivariantMap.comp ψ)), ∀ t a, c.onI (s₀.proj (Γ (t, a)), 1) = s₁.proj a :=
  glueSpaceOver_equivalent_iff hψ hψ' hτ hG hX

/-- **The First Classification Theorem** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.5.1 (p. 249)). Let `G` be a compact Lie group and `X` a hereditarily paracompact space
with a collar `c` of its connected boundary `B`, with orbit type `G/K` over `B` and `G/H` over
`X - B`. Then `ψ ↦ W(ρ, σ, ψ)` maps the equivariant maps `ψ : E(ρ|B₁) → F` over `B` onto the
equivalence classes over `X` of Hausdorff `G`-spaces over `X` with regular bundle `ρ` and singular
bundle `σ`, and `W(ρ, σ, ψ) ≅ W(ρ, σ, ψ')` exactly when `ψ` and `ψ'` lie in one orbit of `Θ₀`. That
`W(ρ, σ, ψ)` has these bundles is `theorem_V_5_1_bundles`. -/
theorem theorem_V_5_1 [CompactSpace G] [ConnectedSpace B]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : HereditarilyParacompact X)
    {K H : Subgroup G} (hK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)
    (hH : ∀ x ∉ range c.bottom, τ x = OrbitType.mk H) :
    (∀ {W : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
      (s : SpaceOver τ W), (s.restrict c.regular).Equivalent s₁ →
        (s.singularPart c).Equivalent s₀ →
        ∃ (ψ : EquivariantMap G (topPart c s₁) F)
          (hψ : ∀ a, c.onI (s₀.proj (ψ a), 1) = s₁.proj a),
          (glueSpaceOver hψ (BoundaryCollar.orbitStructure_collar_eq hH)).Equivalent s) ∧
    ∀ {ψ ψ' : EquivariantMap G (topPart c s₁) F} (hψ : ∀ a, c.onI (s₀.proj (ψ a), 1) = s₁.proj a)
      (hψ' : ∀ a, c.onI (s₀.proj (ψ' a), 1) = s₁.proj a),
      (glueSpaceOver hψ (BoundaryCollar.orbitStructure_collar_eq hH)).Equivalent
          (glueSpaceOver hψ' (BoundaryCollar.orbitStructure_collar_eq hH)) ↔
        ∃ (μ : EquivariantHomeomorph G E E) (hμ : ∀ e, s₁.proj (μ e) = s₁.proj e)
          (θ : EquivariantHomeomorph G F F) (_ : ∀ y, s₀.proj (θ y) = s₀.proj y)
          (Γ : EquivariantHomotopy (ψ'.comp (topPartMap μ.toEquivariantMap hμ))
            (θ.toEquivariantMap.comp ψ)), ∀ t a, c.onI (s₀.proj (Γ (t, a)), 1) = s₁.proj a :=
  ⟨fun s hreg hsing => theorem_V_5_1_surjective hG hX hK hH s hreg hsing,
    fun hψ hψ' => theorem_V_5_1_equivalent_iff hG hX _ hψ hψ'⟩

/-- **Theorem V.5.1, the bundles of `W(ρ, σ, ψ)`** (Bredon, *Introduction to Compact Transformation
Groups*, Section V.5 (pp. 247–249)). For a compact group `G` and an equivariant map
`ψ : E(ρ|B₁) → F` over `B`, the `G`-space `W(ρ, σ, ψ)` over `X` has regular bundle `ρ` and singular
bundle `σ`: its part over `X₁` is equivalent to `E` over `X₁`, and its part over the boundary to `F`
over `B`. -/
theorem theorem_V_5_1_bundles [IsTopologicalGroup G] [CompactSpace G]
    (hτ : ∀ b (t : I), 0 < t → τ (c.onI (b, t)) = τ (c.onI (b, 1)))
    {ψ : EquivariantMap G (topPart c s₁) F} (hψ : ∀ a, c.onI (s₀.proj (ψ a), 1) = s₁.proj a) :
    ((glueSpaceOver hψ hτ).restrict c.regular).Equivalent s₁ ∧
      ((glueSpaceOver hψ hτ).singularPart c).Equivalent s₀ :=
  ⟨glueSpaceOver_restrict_regular_equivalent hψ hτ, glueSpaceOver_singularPart_equivalent hψ hτ⟩

end CompactTransformationGroups
