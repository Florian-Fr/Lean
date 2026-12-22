module

public import TopComb.TransformationGroups.TubeTheoremStraightening
public import TopComb.TransformationGroups.SpaceOverGluingHomotopy
public import TopComb.TransformationGroups.TubeTheoremAssembly

/-!
# The Tube Theorem and the spaces `W(ρ, σ, ψ)`: Sections V.4 and V.5

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972):
the Tube Theorem V.4.2 (pp. 242–244) with its second part and, for Section V.5 (pp. 246–247), the
`G`-space `W(ρ, σ, ψ)` over a space `X` with a collar and its invariance under equivariant
homotopies of `ψ` over `B`.

Encodings. As in `CompactTransformationGroups/ChapterV/Straightening.lean`, the mapping cylinder
`M_π` of `π = R_a : G/H → G/K` (`TopComb.homogeneousMap H K a ha`) is
`TauCeti.MappingCylinder π.toContinuousMap` with the base `G/K` at height `1`; the book's
parameter `t` is `1 - height`. `S = S(π)` is `TopComb.straighteningSubgroup a ha`; it acts on
`G/H` and `G/K` (scoped instances of `TopComb.TubeTheorem`) and `M_π ×_S X` is
`TauCeti.BalancedProduct S M_π X`, on which `G` acts by `g [m, x] = [g m, x]`
(`TopComb.balancedProductSMulLeft`). Right actions of `S` are written as left actions through
inverses. The map `X → B` of the bundle is any `S`-invariant map `p : X → B`; "over `I × B`" means
that heights and the images in `B` correspond.

In Theorem V.4.2 the `G`-space `W` over `I × B` is `s : TopComb.SpaceOver ω W`, and `π` is the
canonical projection `TopComb.cosetProjection hHK : G/H' → G/K` for a subgroup `H' ⊆ K` of type
`G/H`; then `S = S(π)` is `[N(H') ∩ N(K)]/H'`, the range of `TopComb.straighteningHom hHK` in
`Homeo_I^G(M_π)` (with the compact-open topology, `TopComb.CompactOpenHomeomorph`), acting on
`G/H'` and `G/K` by the scoped instances `TopComb.TubeTheorem.rangeSourceAction` and
`rangeTargetAction`. A principal `S`-bundle is a map `p_X : X → B` with
`TopComb.HasEquivariantCharts S p_X`.

A `G`-space over `X` is `TopComb.SpaceOver τ W` (an orbit structure `τ : X → 𝒪_G` and a
homeomorphism `W/G ≅ X` carrying the orbit structure of `W` to `τ`), and equivalence over `X` is
`TopComb.SpaceOver.Equivalent`. A space `X` with boundary `B` comes with a collar as data:
`c : TopComb.BoundaryCollar B X`, a closed embedding `B × [0, 2] → X` with open image of
`B × [0, 2)`; `X₁ = X - c(B × [0, 1))` is `c.regular` and `B₁ = c(B × {1})`. The regular bundle `ρ`
is a `G`-space `E` over `X₁`, the singular bundle `σ` a `G`-space `F` over `B` (with the orbit
structure `b ↦ τ(c(b, 0))`), and `E(ρ|B₁)` is `TopComb.topPart c s₁`. An equivariant homotopy
over `B` is a `EquivariantHomotopy ψ₀ ψ₁` whose stages all lie over `B`.
-/

@[expose] public section

open Set MulAction TopComb Topology TauCeti TauCeti.MappingCylinder TopComb.MappingCylinder
  unitInterval

open scoped TopComb.TubeTheorem TopComb.CompactOpenHomeomorph

attribute [local instance] TopComb.balancedProductSMulLeft
  TopComb.continuousConstSMul_balancedProductSMulLeft TopComb.smulCommClass_straighteningSubgroup
  TopComb.smulCommClass_straighteningSubgroup_source
  TopComb.smulCommClass_straighteningSubgroup_target TopComb.smulCommClass_range_straighteningHom
  TopComb.smulCommClass_range_source TopComb.smulCommClass_range_target

namespace CompactTransformationGroups

universe u v w u₁ u₂

section Tube

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Theorem V.4.2, second part** (p. 242; proof p. 244). Let `H ⊆ a⁻¹ K a` be closed subgroups
of the compact group `G`, `π = R_a : G/H → G/K` and `S = S(π)`. For every `S`-space `X` with an
`S`-invariant map `p : X → B` (in particular for the principal `S`-bundle `X → B` of the first
part), the mapping cylinder of the `G`-map `φ = π ×_S X : G/H ×_S X → G/K ×_S X` is equivalent to
`M_π ×_S X` over `I × B`: there is an equivariant homeomorphism `Θ : M_φ ≅ M_π ×_S X` such that,
if `Θ(m) = [z, x]`, then `m` and `z` have the same height and `m` lies over `p(x)`. -/
theorem theorem_V_4_2_second_part {H K : Subgroup G} (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (a : G) (ha : ∀ h ∈ H, a * h * a⁻¹ ∈ K) (X : Type*)
    [TopologicalSpace X] [MulAction (straighteningSubgroup a ha) X] {B : Type*} (p : X → B)
    (hp : ∀ (s : straighteningSubgroup a ha) x, p (s • x) = p x) :
    ∃ Θ : EquivariantHomeomorph G
        (TauCeti.MappingCylinder (straighteningBalancedMap a ha X).toContinuousMap)
        (BalancedProduct (straighteningSubgroup a ha)
          (TauCeti.MappingCylinder (homogeneousMap H K a ha).toContinuousMap) X),
      ∀ m z x, Θ m = BalancedProduct.mk _ z x →
        height _ m = height _ z ∧ balancedProj _ _ p (proj _ m) = p x :=
  exists_straighteningCylinder a ha X hH hK p hp

/-- **Theorem V.4.2, the Tube Theorem** (pp. 242–244). Let `G` be a compact Lie group and `W` a
Hausdorff `G`-space over `I × B` (`s : SpaceOver ω W`), `B` connected and `I × B` hereditarily
paracompact, whose orbits over `0 × B` have type `G/K` and whose other orbits have type `G/H`.
Then `K` is closed and there is a closed subgroup `H' ⊆ K` with `G/H'` of type `G/H` such that,
for the canonical projection `π : G/H' → G/K` and `S = S(π) = [N(H') ∩ N(K)]/H'` (the range of
`TopComb.straighteningHom`):

* there are a principal `S`-bundle `X → B` and an equivariant homeomorphism `M_π ×_S X ≅ W` over
  `I × B`: `[m, x]` lies over `(1 - height(m), p_X(x))`;
* for `φ = π ×_S X : G/H' ×_S X → G/K ×_S X` there is an equivariant homeomorphism `M_φ ≅ W` over
  `I × B`: `m` lies over `(1 - height(m), b)`, `b` the image in `B` of its retraction to
  `G/K ×_S X`;
* `X` is unique up to equivalence: two such bundles `X, X'` (with homeomorphisms as in the first
  item) are equivalent by an `S`-equivariant homeomorphism `X ≅ X'` over `B`.

Readings: `I × B` hereditarily paracompact replaces "`B` locally connected, paracompact and of
the homotopy type of a CW complex" (the covering homotopy theorem is used in the form
`TopComb.exists_covering_homotopy`); `π` is the canonical projection for a subgroup `H'` of type
`G/H` inside `K`, the choice made in the proof of the book. -/
theorem theorem_V_4_2 {B : Type v} {W : Type w} [TopologicalSpace B] [TopologicalSpace W]
    [MulAction G W] [ContinuousSMul G W] [T2Space W] {ω : I × B → OrbitType G}
    (s : SpaceOver ω W) [ConnectedSpace B] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hBp : HereditarilyParacompact (I × B)) {H K : Subgroup G}
    (hK : ∀ u, ω (0, u) = OrbitType.mk K) (hH : ∀ z : I × B, z.1 ≠ 0 → ω z = OrbitType.mk H) :
    ∃ (H' : Subgroup G) (hHK : H' ≤ K), IsClosed (H' : Set G) ∧ IsClosed (K : Set G) ∧
      OrbitType.mk H' = OrbitType.mk H ∧
      (∃ (X : Type (max u v w)) (_ : TopologicalSpace X) (_ : T2Space X)
        (_ : MulAction (straighteningHom hHK).range X) (pX : X → B),
        HasEquivariantCharts (straighteningHom hHK).range pX ∧
        (∃ e : BalancedProduct (straighteningHom hHK).range
            (TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap) X ≃ₜ W,
          (∀ (g : G) m x,
            e (BalancedProduct.mk _ (g • m) x) = g • e (BalancedProduct.mk _ m x)) ∧
          ∀ m x, s.proj (e (BalancedProduct.mk _ m x)) =
            (σ (height (cosetProjection hHK).toContinuousMap m), pX x)) ∧
        ∃ F : TauCeti.MappingCylinder (balancedEquivariantMap X (cosetProjection hHK)
            (cosetProjection_range_smul hHK)).toContinuousMap ≃ₜ W,
          (∀ (g : G) m, F (g • m) = g • F m) ∧
          ∀ m, s.proj (F m) = (σ (height _ m), balancedProj _ _ pX (proj _ m))) ∧
      ∀ {X : Type u₁} {X' : Type u₂} [TopologicalSpace X] [T2Space X]
        [MulAction (straighteningHom hHK).range X] [TopologicalSpace X'] [T2Space X']
        [MulAction (straighteningHom hHK).range X'] {pX : X → B} {pX' : X' → B}
        (_ : HasEquivariantCharts (straighteningHom hHK).range pX)
        (_ : HasEquivariantCharts (straighteningHom hHK).range pX')
        (e : BalancedProduct (straighteningHom hHK).range
          (TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap) X ≃ₜ W)
        (e' : BalancedProduct (straighteningHom hHK).range
          (TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap) X' ≃ₜ W),
        (∀ (g : G) m x,
          e (BalancedProduct.mk _ (g • m) x) = g • e (BalancedProduct.mk _ m x)) →
        (∀ m x, s.proj (e (BalancedProduct.mk _ m x)) =
          (σ (height (cosetProjection hHK).toContinuousMap m), pX x)) →
        (∀ (g : G) m x,
          e' (BalancedProduct.mk _ (g • m) x) = g • e' (BalancedProduct.mk _ m x)) →
        (∀ m x, s.proj (e' (BalancedProduct.mk _ m x)) =
          (σ (height (cosetProjection hHK).toContinuousMap m), pX' x)) →
        ∃ f : X ≃ₜ X', (∀ (l : (straighteningHom hHK).range) x, f (l • x) = l • f x) ∧
          ∀ x, pX' (f x) = pX x :=
  exists_tubeTheorem s hG hBp hK hH

end Tube

section Glue

variable {G : Type*} [Group G] {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {c : BoundaryCollar B X} {τ : X → OrbitType G}
  {E F : Type*} [TopologicalSpace E] [MulAction G E] [TopologicalSpace F] [MulAction G F]

/-- **The `G`-space `W(ρ, σ, ψ)` over `X`** (pp. 246–247). Let `τ` be an orbit structure on `X`
constant along the segments `c({b} × (0, 1])`, `E` a `G`-space over `X₁`, `F` a `G`-space over `B`
and `ψ : E(ρ|B₁) → F` an equivariant map over `B`. Then `W(ρ, σ, ψ) = E ∪ M_ψ` is a `G`-space
over `X`, with `[t, a] ∈ M_ψ` over `c(b, 1 - t)` for `a` over `c(b, 1)`. -/
theorem section_V_5_glueSpaceOver [TopologicalSpace G] [ContinuousConstSMul G E]
    [ContinuousConstSMul G F] (s₁ : SpaceOver (fun x : c.regular => τ x) E)
    (s₀ : SpaceOver (fun b => τ (c.onI (b, 0))) F) (ψ : EquivariantMap G (topPart c s₁) F)
    (hψ : ∀ a, c.onI (s₀.proj (ψ a), 1) = s₁.proj a)
    (hτ : ∀ b (t : I), 0 < t → τ (c.onI (b, t)) = τ (c.onI (b, 1))) :
    ∃ s : SpaceOver τ (GlueSpace c s₁ ψ),
      (∀ e, s.proj (CylinderAttach.inlMap _ _ e) = s₁.proj e) ∧
      (∀ t a, s.proj (CylinderAttach.cylMap _ _ (mkCyl ψ.toContinuousMap (t, a))) =
        c.onI (s₀.proj (ψ a), σ t)) ∧
      ∀ y, s.proj (CylinderAttach.cylMap _ _ (mkBase ψ.toContinuousMap y)) =
        c.onI (s₀.proj y, 0) :=
  ⟨glueSpaceOver hψ hτ, fun _ => rfl, fun t a => glueProj_cylMap_mkCyl hψ t a,
    fun y => glueProj_cylMap_mkBase hψ y⟩

/-- **Homotopy invariance of `W(ρ, σ, ψ)`** (p. 247). Let `G` be a compact Lie group and `X`
hereditarily paracompact. If `Γ` is an equivariant homotopy over `B` from `ψ₀` to
`ψ₁ : E(ρ|B₁) → F`, then `W(ρ, σ, ψ₀)` and `W(ρ, σ, ψ₁)` are equivalent over `X`. -/
theorem section_V_5_homotopy_invariance [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : HereditarilyParacompact X)
    [ContinuousSMul G E] [ContinuousSMul G F] [T2Space E] [T2Space F]
    {s₁ : SpaceOver (fun x : c.regular => τ x) E} {s₀ : SpaceOver (fun b => τ (c.onI (b, 0))) F}
    {ψ₀ ψ₁ : EquivariantMap G (topPart c s₁) F} (Γ : EquivariantHomotopy ψ₀ ψ₁)
    (hΓ : ∀ t a, c.onI (s₀.proj (Γ (t, a)), 1) = s₁.proj a)
    (hτ : ∀ b (t : I), 0 < t → τ (c.onI (b, t)) = τ (c.onI (b, 1))) :
    (glueSpaceOver (homotopy_over_zero hΓ) hτ).Equivalent
      (glueSpaceOver (homotopy_over_one hΓ) hτ) :=
  glueSpaceOver_equivalent_of_homotopy hG hX hΓ hτ

end Glue

end CompactTransformationGroups
