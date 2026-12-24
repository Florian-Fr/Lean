module

public import TopComb.EquivariantHomotopy.StableSplitting.AdjacentSplitting
public import TopComb.EquivariantHomotopy.StableSplittingLie.FixedPointInjective
public import TopComb.EquivariantHomotopy.StableSplittingLie.SplittingMap
public import TopComb.EquivariantHomotopy.WirthmullerLie.StemInductionLie

/-!
# The splitting maps for spaces with a map to a classifying space

Let `H` be a closed subgroup of the compact Lie group `G`, `N = NH`, `W = N/H`, let `EW` be a
`W`-space, `X` a pointed Hausdorff `G`-space and `E` a `G`-space.

* `TopComb.NormalizerTangent I H`: the tangent representation of `G/N` with an invariant norm. It
  enters the Wirthmüller isomorphism (6.14) of T. tom Dieck, *Transformation Groups*, de Gruyter,
  1987; it exists for each closed subgroup (`TopComb.NormalizerTangent.nonempty`).
* `TopComb.familySplittingLie`: the map
  `ω₀ᵂ(T'; Sᵇ ∧ ((EW × E^H)⁺ ∧ X^H)) → ω₀ᴳ(T; Sᵇ ∧ (E⁺ ∧ X))`, which for a point `E` is the map
  `ζ_H` of p. 153 of the book.
* `TopComb.map_familySplittingLie`: the maps are natural in the `G`-space `E`.
-/

@[expose] public section

noncomputable section

open Set Topology

open scoped ContDiff Manifold

namespace TopComb

universe u v

/-! ### The tangent representation of `G/N` -/

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G]

/-- The tangent representation of `G/N` at `eN`, `N` the normalizer of `H`, with an invariant
norm: a normed `N`-module `L` and an equivariant isomorphism of `L` with the tangent space. -/
structure NormalizerTangent (H : Subgroup G) where
  isClosed : IsClosed (Subgroup.normalizer (H : Set G) : Set G)
  /-- The normed space `L`. -/
  L : Type
  [normed : NormedAddCommGroup L]
  [real : NormedSpace ℝ L]
  [finite : FiniteDimensional ℝ L]
  [action : DistribMulAction (Subgroup.normalizer (H : Set G)) L]
  [commutes : SMulCommClass (Subgroup.normalizer (H : Set G)) ℝ L]
  /-- The isomorphism with the tangent space. -/
  equiv : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I (Subgroup.normalizer (H : Set G))
  norm_smul : ∀ (n : Subgroup.normalizer (H : Set G)) (l : L), ‖n • l‖ = ‖l‖
  equiv_smul : letI := cosetIsotropyAction I isClosed
    ∀ (n : Subgroup.normalizer (H : Set G)) l, equiv (n • l) = n • equiv l

attribute [instance] NormalizerTangent.normed NormalizerTangent.real NormalizerTangent.finite
  NormalizerTangent.action NormalizerTangent.commutes

/-- The tangent representation with an invariant norm exists for each closed subgroup. -/
theorem NormalizerTangent.nonempty [CompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    Nonempty (NormalizerTangent I H) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hN := Subgroup.isClosed_normalizer hH
  obtain ⟨L, _, _, _, _, _, θ, h1, h2⟩ := exists_tangent_representation I hN
  exact ⟨⟨hN, L, θ, h1, h2⟩⟩

end Tangent

/-! ### Continuity of actions -/

/-- The action of a compact group on `Sᵇ ∧ (E⁺ ∧ X)` is continuous. -/
theorem SphereHalfSmash.continuousSMul_of_compactGroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (E : Type*) [TopologicalSpace E] [MulAction G E]
    [ContinuousSMul G E] {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ) : ContinuousSMul G (SphereHalfSmash E hx₀ b) := by
  have h1 : ContinuousSMul G (HalfSmash E hx₀) := by
    have : ContinuousSMul G (AddBasepoint E × X) := inferInstance
    infer_instance
  have h2 : ContinuousSMul G (TrivialRep G b) := ⟨continuous_snd⟩
  exact StableOver.continuousSMul_repSuspension_of_compactGroup (TrivialRep G b) _

/-! ### The groups `ω₀ᴳ(T; Sᵇ ∧ (E⁺ ∧ X))` as functors in `E` -/

section Classes

variable {G : Type*} [Group G] [TopologicalSpace G] {T X : Type*} [TopologicalSpace T]
  [MulAction G T] {t₀ : T} (ht₀ : ∀ g : G, g • t₀ = t₀) [TopologicalSpace X] [MulAction G X]
  {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ)

/-- The group `ω₀ᴳ(T; Sᵇ ∧ (E⁺ ∧ X))` over the continuous representations of `G`. -/
abbrev HalfSmashClasses (E : Type*) [TopologicalSpace E] [MulAction G E] : Type _ :=
  StableClassesOver (AdmissibleReps.continuous G) ht₀
    (SphereHalfSmash.fix (E := E) (hx₀ := hx₀) (b := b))

namespace HalfSmashClasses

variable {E E' E'' : Type*} [TopologicalSpace E] [MulAction G E] [TopologicalSpace E']
  [MulAction G E'] [TopologicalSpace E''] [MulAction G E'']

/-- The homomorphism `ω₀ᴳ(T; Sᵇ ∧ (E⁺ ∧ X)) → ω₀ᴳ(T; Sᵇ ∧ (E'⁺ ∧ X))` of a `G`-map `E → E'`. -/
def map (φ : EquivariantMap G E E') :
    HalfSmashClasses ht₀ hx₀ b E →+ HalfSmashClasses ht₀ hx₀ b E' :=
  StableClassesOver.mapHom (.id G t₀) (SphereHalfSmash.map hx₀ b φ)

variable {ht₀ hx₀ b}

/-- The identity of `E` induces the identity. -/
theorem map_id (z : HalfSmashClasses ht₀ hx₀ b E) : map ht₀ hx₀ b (.id G E) z = z := by
  rw [map, SphereHalfSmash.map_id, StableClassesOver.mapHom_id]
  rfl

/-- The induced maps are compatible with composition. -/
theorem map_map (ψ : EquivariantMap G E' E'') (φ : EquivariantMap G E E')
    (z : HalfSmashClasses ht₀ hx₀ b E) :
    map ht₀ hx₀ b ψ (map ht₀ hx₀ b φ z) = map ht₀ hx₀ b (ψ.comp φ) z := by
  rw [map, map, map, SphereHalfSmash.map_comp]
  exact StableClassesOver.mapHom_mapHom _ _ _ _ z

/-- Equivariantly homotopic maps induce the same homomorphism. -/
theorem map_congr {φ ψ : EquivariantMap G E E'} (h : EquivariantHomotopic φ ψ) :
    map ht₀ hx₀ b φ = map ht₀ hx₀ b ψ :=
  StableClassesOver.mapHom_congr (.refl _) (SphereHalfSmash.map_homotopic hx₀ b h)

/-- A `G`-homotopy equivalence `E → E'` induces an isomorphism. -/
theorem bijective_map {φ : EquivariantMap G E E'} {ψ : EquivariantMap G E' E}
    (h : EquivariantHomotopic (ψ.comp φ) (.id G E))
    (h' : EquivariantHomotopic (φ.comp ψ) (.id G E')) : Function.Bijective (map ht₀ hx₀ b φ) :=
  Function.bijective_iff_has_inverse.2 ⟨map ht₀ hx₀ b ψ,
    fun z ↦ by rw [map_map, map_congr h, map_id], fun z ↦ by rw [map_map, map_congr h', map_id]⟩

/-- For the empty space `E` the group is zero. -/
theorem eq_zero_of_isEmpty [IsEmpty E] (z : HalfSmashClasses ht₀ hx₀ b E) : z = 0 := by
  have h : PointedEquivariantMap.id G (Smash.base : SphereHalfSmash E hx₀ b) =
      .const Smash.base SphereHalfSmash.fix :=
    Subtype.ext (EquivariantMap.ext fun z ↦ SphereHalfSmash.eq_base_of_isEmpty z)
  refine (DFunLike.congr_fun StableClassesOver.mapHom_id z).symm.trans ?_
  rw [h]
  exact DFunLike.congr_fun (StableClassesOver.mapHom_const_right _) z

end HalfSmashClasses

end Classes

/-! ### The splitting maps -/

section Splitting

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ F M} [I.Boundaryless]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G]
  {H : Subgroup G} (A : NormalizerTangent I H) {T T' : Type*} [TopologicalSpace T] [MulAction G T]
  [ContinuousSMul G T] {t₀ : T} {ht₀ : ∀ g : G, g • t₀ = t₀} [TopologicalSpace T']
  [MulAction (NormalizerQuotient H) T'] {t₀' : T'}
  {ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀'}
  {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ) {EW : Type u} [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW]

omit [IsTopologicalGroup G] [T2Space G] in
/-- The normalizer of a closed subgroup of a compact group is compact. -/
theorem NormalizerTangent.compactSpace (A : NormalizerTangent I H) :
    CompactSpace (Subgroup.normalizer (H : Set G)) :=
  isCompact_iff_compactSpace.1 A.isClosed.isCompact

omit [T2Space G] in
/-- The quotient `NH/H` of a compact group is compact. -/
theorem NormalizerTangent.compactSpace_quotient (A : NormalizerTangent I H) :
    CompactSpace (NormalizerQuotient H) :=
  have := A.compactSpace
  (weylProj_surjective H).compactSpace (isOpenQuotientMap_weylProj H).continuous

variable (EW) in
omit [T2Space X] [T2Space G] in
/-- The action of `W = NH/H` on `Sᵇ ∧ ((EW × E^H)⁺ ∧ X^H)` is continuous. -/
theorem NormalizerTangent.continuousSMul_source (A : NormalizerTangent I H) (E : Type*)
    [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] :
    ContinuousSMul (NormalizerQuotient H) (SphereHalfSmash (EW × MulAction.fixedPoints H E)
      (fixedBase_fix H hx₀) b) :=
  have := A.compactSpace_quotient
  have := continuousSMul_weyl_fixedPoints H E
  have := continuousSMul_weyl_fixedPoints H X
  SphereHalfSmash.continuousSMul_of_compactGroup _ (fixedBase_fix H hx₀) b

variable (EW) in
/-- **The splitting map** `ω₀ᵂ(T'; Sᵇ ∧ ((EW × E^H)⁺ ∧ X^H)) → ω₀ᴳ(T; Sᵇ ∧ (E⁺ ∧ X))` for a
`G`-space `E`, where `G` is a compact Lie group (compare T. tom Dieck, *Transformation Groups*,
p. 153). -/
def familySplittingLie (s : SourceModel H t₀' t₀) (E : Type*) [TopologicalSpace E] [MulAction G E]
    [ContinuousSMul G E] :
    HalfSmashClasses ht₀' (fixedBase_fix H hx₀) b (EW × MulAction.fixedPoints H E) →+
      HalfSmashClasses ht₀ hx₀ b E :=
  have := SphereHalfSmash.continuousSMul_of_compactGroup E hx₀ b
  have := A.compactSpace
  have := A.continuousSMul_source hx₀ b EW E
  StableClassesOver.splittingLie (hN := A.isClosed) A.norm_smul A.equiv_smul s.proj
    (familyWeylMap H hx₀ b EW E)

/-- **Naturality of the splitting maps** in the `G`-space `E`. -/
theorem map_familySplittingLie (s : SourceModel H t₀' t₀) {E E' : Type*} [TopologicalSpace E]
    [MulAction G E] [ContinuousSMul G E] [TopologicalSpace E'] [MulAction G E']
    [ContinuousSMul G E'] (φ : EquivariantMap G E E')
    (z : HalfSmashClasses ht₀' (fixedBase_fix H hx₀) b (EW × MulAction.fixedPoints H E)) :
    HalfSmashClasses.map ht₀ hx₀ b φ (familySplittingLie A hx₀ b EW s E z) =
      familySplittingLie A hx₀ b EW s E' (HalfSmashClasses.map ht₀' (fixedBase_fix H hx₀) b
        (weylProdMap H EW φ) z) := by
  have := SphereHalfSmash.continuousSMul_of_compactGroup E hx₀ b
  have := SphereHalfSmash.continuousSMul_of_compactGroup E' hx₀ b
  have := A.compactSpace
  have := A.continuousSMul_source hx₀ b EW E
  have := A.continuousSMul_source hx₀ b EW E'
  refine (StableClassesOver.mapHom_splittingLie (hN := A.isClosed) A.norm_smul A.equiv_smul s.proj
    (familyWeylMap H hx₀ b EW E) _ z).trans (Eq.trans ?_ (StableClassesOver.splittingLie_mapHom
      (hN := A.isClosed) A.norm_smul A.equiv_smul s.proj (familyWeylMap H hx₀ b EW E') _ z).symm)
  refine congrArg (fun c ↦ StableClassesOver.splittingLie (hN := A.isClosed) A.norm_smul
    A.equiv_smul s.proj c z) ?_
  exact SphereHalfSmash.weylMap_ext _ _ fun _ _ _ ↦ rfl

end Splitting

end TopComb
