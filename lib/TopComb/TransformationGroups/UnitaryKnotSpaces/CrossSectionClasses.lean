module

public import TopComb.TransformationGroups.TwoOrbitExamples.SigmaClassification
public import TopComb.TransformationGroups.OverHigherDisksTrivial

/-!
# Classification by the boundary maps of cross sections

Let `G` be a compact Lie group, `H ⊆ K` closed subgroups with `(G/K)^H` connected, `N = N(H)/H` and
`S = (N(H) ∩ N(K))/H`. Let `X` be a contractible metrizable space with a collar of its connected
boundary `B`. Corollary V.6.2 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 257, for `G`-spaces over `X` with orbit types `G/K` on the boundary and
`G/H` off it, in terms of cross sections (`TopComb.SpaceOver.IsCrossSection`):

* `TopComb.SpaceOver.exists_isCrossSection`: every such space has a cross section with some boundary
  map `B → N ⧸ S`;
* `TopComb.SpaceOver.IsCrossSection.equivalent_iff`: two spaces with cross sections are equivalent
  over `X` exactly when the boundary maps are homotopic up to a translation by an element of `N`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Function MulAction unitInterval TauCeti

open scoped TopComb.SecondClassification

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K) {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
  (c : BoundaryCollar B X) {τ : X → OrbitType G}

/-- **Every space with a connected boundary is proper** if `(G/K)^H` is connected (Bredon,
*Introduction to Compact Transformation Groups*, p. 254). -/
theorem isProper_of_isPreconnected [MetrizableSpace X] [ConnectedSpace B]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hc : IsPreconnected (fixedPointsNormalizer H K : Set (G ⧸ K)))
    (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)
    (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)
    {W : Type} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
    (s : SpaceOver τ W) : IsProper.{0, 0, 0, 0} hHK c s := by
  have : MetrizableSpace B := c.isClosedEmbedding_bottom.isEmbedding.metrizableSpace
  have h := isProperTube_of_isPreconnected hHK (s.collarPart c) hG
    HereditarilyParacompact.of_metrizableSpace hH hK hc (fun b => hτK b) fun z hz =>
      hτH _ fun b hb => hz (congrArg Prod.snd (c.injective_onI hb))
  let j : ↥(s.part (range c.collarMap)) ≃ₜ ↥(s.proj ⁻¹' range c.onI) :=
    Homeomorph.setCongr (by rw [s.coe_part, BoundaryCollar.range_collarMap])
  exact isProper_of_isProperTube _ c s (s.collarPart c) j
    (fun g w => rfl) (fun w => (s.onI_collarPart_proj c w).symm) h

variable {hHK c}

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Cross sections are carried along equivalences over `X`. -/
theorem SpaceOver.IsCrossSection.map {W W' : Type*} [TopologicalSpace W] [MulAction G W]
    [TopologicalSpace W'] [MulAction G W'] {s : SpaceOver τ W} {s' : SpaceOver τ W'} {x : C(X, W)}
    {g : C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK)}
    (hx : s.IsCrossSection hHK c x g) (θ : EquivariantHomeomorph G W W')
    (hθ : ∀ w, s'.proj (θ w) = s.proj w) :
    s'.IsCrossSection hHK c ⟨fun p => θ (x p), θ.continuous.comp x.continuous⟩ g := by
  have hst : ∀ w, stabilizer G (θ w) = stabilizer G w := fun w => by
    ext a
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← θ.map_smul]
    exact θ.injective.eq_iff
  exact ⟨fun p => (hθ _).trans (hx.proj_apply p), fun p hp => (hst _).trans (hx.stabilizer_eq p hp),
    fun b n hn a => by
      rw [← hx.mem_stabilizer_iff b n hn a, ← hst (x (c.onI (b, 0)))]
      rfl⟩

section Classes

variable [MetrizableSpace X] [ContractibleSpace X] [ConnectedSpace B]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  (hc : IsPreconnected (fixedPointsNormalizer H K : Set (G ⧸ K)))
  (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)
  (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)
include hG hH hK hc hτK hτH

variable (hHK) in
/-- The classification of Corollary V.6.2 in terms of the reductions of the product bundle. -/
theorem exists_crossSection_classification :
    ∃ Φ : ∀ (W : Type) [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W],
        SpaceOver τ W → RegularMapInvariants hHK B,
      (∀ (W W' : Type) [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
        [TopologicalSpace W'] [MulAction G W'] [ContinuousSMul G W'] [T2Space W']
        (s : SpaceOver τ W) (s' : SpaceOver τ W'), s.Equivalent s' ↔ Φ W s = Φ W' s') ∧
      (∀ (W : Type) [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
        (s : SpaceOver τ W) (x : C(X, W)) (g), s.IsCrossSection hHK c x g →
          Φ W s = Quotient.mk _ (Quotient.mk _ g)) ∧
      ∀ (W : Type) [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
        (s : SpaceOver τ W), ∃ x g, s.IsCrossSection hHK c x g := by
  have hX : HereditarilyParacompact X := .of_metrizableSpace
  have : ContractibleSpace c.regular := c.contractibleSpace_regular
  have := t2Space_normalizerQuotient hH
  let P := ProductRegular H c
  have : T2Space P := inferInstanceAs (T2Space (TrivialPrincipal _ _))
  have hP := hasEquivariantCharts_productRegular H c
  obtain ⟨Ψ, hΨ⟩ := secondClassification_contractible hHK c hP hG hH hK hτK hτH hX
  obtain ⟨e, he, hep⟩ := exists_regular_trivialization c hP hX
  let Y : ∀ (W : Type) [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W],
      SpaceOver τ W → ProperSpaceOver hHK c hP hτH := fun W _ _ _ _ s =>
    ⟨W, s, isProper_of_isPreconnected hHK c hG hH hK hc hτK hτH s,
      restrict_regular_equivalent_regularSpaceOver c hP hτH
        HereditarilyParacompact.of_metrizableSpace hG hH s⟩
  have hY : ∀ (W : Type) [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
      (s : SpaceOver τ W) (x : C(X, W)) (g), s.IsCrossSection hHK c x g →
        Ψ.symm (Quotient.mk _ (Y W s)) = Quotient.mk _ (Quotient.mk _ g) := by
    intro W _ _ _ _ s x g hx
    obtain ⟨Q, _, _, _, pQ, f, hf, hg, hQ⟩ :=
      hx.exists_ofReduction_equivalent _ _ hP hτH hG hH hK hτK e he hep
    rw [Equiv.symm_apply_eq, hΨ e he hep hf g hg]
    exact Quotient.sound hQ.symm
  refine ⟨fun W _ _ _ _ s => Ψ.symm (Quotient.mk _ (Y W s)), ?_, hY, ?_⟩
  · intro W W' _ _ _ _ _ _ _ _ s s'
    rw [Ψ.symm.injective.eq_iff]
    exact Iff.symm (Quotient.eq (r := properSpaceSetoid hHK c hP hτH) (x := Y W s)
      (y := Y W' s'))
  · intro W _ _ _ _ s
    obtain ⟨a, ha⟩ := Ψ.surjective (Quotient.mk _ (Y W s))
    induction a using Quotient.inductionOn with
    | h a =>
    induction a using Quotient.inductionOn with
    | h g =>
    obtain ⟨Q, _, _, _, pQ, f, hf, hg⟩ := exists_isReduction_of_map hHK e he hG hH hK hep g
      (hP := hP)
    rw [hΨ e he hep hf g hg] at ha
    obtain ⟨θ, hθ⟩ := Quotient.exact ha
    obtain ⟨x, hx⟩ := exists_isCrossSection_ofReduction (hHK := hHK) (c := c) hP hτH hG hH hK hτK
      e he hep hf g hg
    exact ⟨_, g, hx.map θ hθ⟩

variable (hHK) in
/-- **Every space has a cross section** with the isotropy groups `H` off the boundary and
`n K n⁻¹` on it (compare Bredon, *Introduction to Compact Transformation Groups*,
Corollary V.6.2 (p. 257)). -/
theorem SpaceOver.exists_isCrossSection {W : Type} [TopologicalSpace W] [MulAction G W]
    [ContinuousSMul G W] [T2Space W] (s : SpaceOver τ W) :
    ∃ x g, s.IsCrossSection hHK c x g := by
  obtain ⟨-, -, -, h⟩ := exists_crossSection_classification hHK hG hH hK hc hτK hτH
  exact h W s

/-- **The classification by boundary maps** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary V.6.2 (p. 257)): spaces with cross sections with the boundary maps `g`, `g'` are
equivalent over `X` exactly when `g'` is homotopic to a translate `n g`, `n ∈ N`. -/
theorem SpaceOver.IsCrossSection.equivalent_iff {W W' : Type} [TopologicalSpace W] [MulAction G W]
    [ContinuousSMul G W] [T2Space W] [TopologicalSpace W'] [MulAction G W'] [ContinuousSMul G W']
    [T2Space W'] {s : SpaceOver τ W} {s' : SpaceOver τ W'} {x : C(X, W)} {x' : C(X, W')}
    {g g' : C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK)}
    (hx : s.IsCrossSection hHK c x g) (hx' : s'.IsCrossSection hHK c x' g') :
    s.Equivalent s' ↔ ∃ n : NormalizerQuotient H, (translateMap n g').Homotopic g := by
  obtain ⟨Φ, h₁, h₂, -⟩ := exists_crossSection_classification hHK hG hH hK hc hτK hτH
  rw [h₁, h₂ W s x g hx, h₂ W' s' x' g' hx']
  refine (Quotient.eq (r := orbitRel _ _)).trans (orbitRel_apply.trans ?_)
  refine ⟨fun ⟨n, hn⟩ => ⟨n, Quotient.exact hn⟩, fun ⟨n, hn⟩ => ⟨n, Quotient.sound hn⟩⟩

end Classes

end TopComb
