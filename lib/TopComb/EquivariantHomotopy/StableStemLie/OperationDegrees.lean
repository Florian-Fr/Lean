module

public import TopComb.BurnsideRingLie.Functoriality
public import TopComb.EquivariantHomotopy.StableStemLie.BurnsideImage

/-!
# Restriction and fixed points of stable self-maps of `S⁰` for compact Lie groups

Let `V` be a continuous complex representation of a topological group `G` and `f : S^V → S^V` a
pointed `G`-map.

* For a continuous homomorphism `α : K → G` the restriction `α^* : ω₀ᴳ → ω₀ᴷ` sends the class of `f`
  to the class of `f`, considered as a `K`-map of the sphere of `α^*V`
  (`TopComb.resRingHomContinuous_stemClassOver`). Its degrees are `d_L(α^* z) = d_{α(L)}(z)`
  (`TopComb.stemDegreeOver_resRingHomContinuous`), and it corresponds to the restriction
  `α^* : A(G) → A(K)` of Burnside rings (`TopComb.stemToBurnside_resRingHomContinuous`).
* For a surjective homomorphism `φ : K → W` which is a quotient map, with kernel `N`, the fixed
  vectors `V^N` of a continuous representation of `K` form a continuous representation of `W`
  (`TopComb.IsFixedRep.continuousSMul`), and `d_L [f^N] = d_{φ⁻¹(L)}[f]`
  (`TopComb.IsFixedRep.stemDegreeOver_eq`).
* For a closed subgroup `H` of a compact Lie group with Weyl group `WH = NH/H` the class of `f^H`
  is sent to the image of the class of `f` under `A(G) → A(WH)`, `[X] ↦ [X^H]`
  (`TopComb.stemToBurnside_fixedPoints`).

The statements are used for T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 244, on the
compatibility of the isomorphisms `A(G) ≅ ω₀ᴳ` with IV.(2.12) and IV.(2.13).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

open AdmissibleReps StableStemOver

attribute [local instance] realSMulCommClass_of_complex

/-! ### Restriction -/

section Restriction

variable {G K : Type} [Group G] [Group K] (α : K →* G)

/-- The representation `α^*V` of `K` on the vector space of the representation `V` of `G`. -/
def ComplexRep.inflated (V : ComplexRep G) : ComplexRep K := ⟨Inflated α V⟩

variable [TopologicalSpace G] [TopologicalSpace K]

theorem inflated_mem_continuous (hα : Continuous α) {V : ComplexRep G} (hV : V ∈ continuous G) :
    V.inflated α ∈ continuous K := by
  have := mem_continuous_iff.1 hV
  refine mem_continuous_iff.2 ⟨?_⟩
  exact (continuous_smul (M := G) (X := V)).comp ((hα.comp continuous_fst).prodMk continuous_snd)

/-- **The restriction on representatives**: `α^* : ω₀ᴳ → ω₀ᴷ` sends the class of a pointed `G`-map
`f : S^V → S^V` to the class of `f`, considered as a `K`-map of the sphere of `α^*V`. -/
theorem resRingHomContinuous_stemClassOver (hα : Continuous α) {V : ComplexRep G}
    (hV : V ∈ continuous G) (f : SphereSelfMap G V) :
    resRingHomContinuous α hα (stemClassOver hV f) =
      stemClassOver (inflated_mem_continuous α hα hV) (SphereSelfMap.pullback (V := V) α f) := by
  refine resRingHom_stemClassOver α _ hV (inflated_mem_continuous α hα hV)
    (LinearEquiv.refl ℂ V : V ≃ₗ[ℂ] V.inflated α) (fun _ _ ↦ rfl) f
    (SphereSelfMap.pullback (V := V) α f) fun v ↦ ?_
  change f.1 (v : OnePoint V) = _
  cases f.1 (v : OnePoint V) <;> rfl

/-- **The degrees of a restriction**: `d_L(α^* z) = d_{α(L)}(z)`. -/
theorem stemDegreeOver_resRingHomContinuous (hα : Continuous α) (L : Subgroup K)
    (z : StableStemOver (continuous G)) :
    stemDegreeOver (continuous K) L (resRingHomContinuous α hα z) =
      stemDegreeOver (continuous G) (L.map α) z := by
  induction z using stemClassOver_induction with | _ V hV f
  rw [resRingHomContinuous_stemClassOver]
  refine (congrArg (stemDegreeAny L) (toStableStem_stemClassOver _ _)).trans
    (Eq.trans ?_ (congrArg (stemDegreeAny (L.map α)) (toStableStem_stemClassOver hV f)).symm)
  rw [← stemDegreeAny_lift_pullbackInvariant, StemInvariant.lift_stemClass]
  rfl

end Restriction

/-! ### Fixed points of the kernel of a homomorphism -/

section Fixed

variable {K W : Type} [Group K] [Group W] {φ : K →* W}

/-- **The fixed vectors form a continuous representation**: let `φ : K → W` be an open surjective
continuous homomorphism and let `ι : U → V` identify the representation `U` of `W` with the fixed
vectors of the kernel of `φ` in the continuous representation `V` of `K`. Then `W` acts continuously
on `U`. -/
theorem IsFixedRep.continuousSMul [TopologicalSpace K] [TopologicalSpace W]
    (hφ : IsOpenQuotientMap φ) {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [FiniteDimensional ℂ U] [DistribMulAction W U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [DistribMulAction K V] [ContinuousSMul K V] {ι : U →ₗ[ℂ] V} (hι : IsFixedRep φ ι) :
    ContinuousSMul W U := by
  have hq : IsOpenQuotientMap (Prod.map φ (id : U → U)) := hφ.prodMap .id
  have he : IsClosedEmbedding ι :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hι.injective)
  refine ⟨hq.isQuotientMap.continuous_iff.2 (he.isInducing.continuous_iff.2 ?_)⟩
  have h : (ι ∘ (fun p : W × U ↦ p.1 • p.2) ∘ Prod.map φ id) = fun p : K × U ↦ p.1 • ι p.2 :=
    funext fun p ↦ hι.map_smul p.1 p.2
  rw [h]
  exact continuous_fst.smul (he.continuous.comp continuous_snd)

/-- **The degrees of a fixed point map**: let `φ : K → W` be a surjective homomorphism, let
`α : K → G` be a homomorphism, and let `ι : U → V` identify the representation `U` of `W` with the
fixed vectors of the kernel of `φ` in the representation `V` of `G`. If the pointed maps
`f : S^V → S^V` and `f₀ : S^U → S^U` satisfy `ι(f₀(u)) = f(ι(u))`, then
`d_L [f₀] = d_{α(φ⁻¹(L))}[f]`. -/
theorem IsFixedRep.stemDegreeOver_eq {G : Type} [Group G] {α : K →* G}
    (hφ : Function.Surjective φ) {𝒜 : AdmissibleReps G} {ℬ : AdmissibleReps W} {U : ComplexRep W}
    {V : ComplexRep G} (hU : U ∈ ℬ) (hV : V ∈ 𝒜) {ι : U →ₗ[ℂ] V}
    (hι : IsFixedRep φ (V := Inflated α V) ι) {f : SphereSelfMap G V} {f₀ : SphereSelfMap W U}
    (h : ∀ u, OnePoint.map ι (f₀.1 u) = f.1 (OnePoint.map ι u)) (L : Subgroup W) :
    stemDegreeOver ℬ L (stemClassOver hU f₀) =
      stemDegreeOver 𝒜 ((L.comap φ).map α) (stemClassOver hV f) := by
  refine (congrArg (stemDegreeAny L) (toStableStem_stemClassOver hU f₀)).trans (Eq.trans ?_
    (congrArg (stemDegreeAny ((L.comap φ).map α)) (toStableStem_stemClassOver hV f)).symm)
  rw [← stemDegreeAny_lift_pullbackInvariant, ← stemDegreeAny_lift_kernelFixedInvariant hφ,
    StemInvariant.lift_stemClass]
  refine congrArg (stemDegreeAny L) (Eq.trans ?_
    (lift_kernelFixedInvariant hφ hι (SphereSelfMap.pullback α f)).symm)
  exact congrArg stemClass (hι.sphereMap_eq hφ (f := SphereSelfMap.pullback α f) h).symm

end Fixed

/-! ### The comparison with the Burnside rings -/

section Burnside

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The restriction and the Burnside rings**: the homomorphisms `ω₀ᴳ → A(G)` and `ω₀ᴷ → A(K)` are
compatible with the restrictions along a continuous homomorphism `α : K → G` of compact Lie
groups. -/
theorem stemToBurnside_resRingHomContinuous {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    [Fact (TopologicalGroup.IsFiniteDimRealLieGroup K)] (α : K →* G) (hα : Continuous α)
    (z : StableStemOver (continuous G)) :
    stemToBurnside K (resRingHomContinuous α hα z) =
      LieBurnsideRing.res α hα (stemToBurnside G z) :=
  LieBurnsideRing.ext_mark fun L ↦ by
    rw [mark_stemToBurnside, stemDegreeOver_resRingHomContinuous, LieBurnsideRing.mark_res]
    rfl

omit [CompactSpace G] [T2Space G] hG in
/-- The projection `NH → NH/H` is an open quotient map. -/
theorem isOpenQuotientMap_normalizerQuotientMk (H : Subgroup G) :
    IsOpenQuotientMap H.normalizerQuotientMk :=
  QuotientGroup.isOpenQuotientMap_mk

omit [CompactSpace G] [T2Space G] hG in
/-- For a continuous representation `V` of `G` and a subgroup `H` the group `WH = NH/H` acts
continuously on `V^H`. -/
theorem weylFixedRep_mem_continuous (H : Subgroup G) {V : ComplexRep G} (hV : V ∈ continuous G)
    {U : ComplexRep (NormalizerQuotient H)} {ι : U →ₗ[ℂ] V}
    (hι : IsFixedRep H.normalizerQuotientMk ι) : U ∈ continuous (NormalizerQuotient H) := by
  have := mem_continuous_iff.1 hV
  exact mem_continuous_iff.2 (hι.continuousSMul (isOpenQuotientMap_normalizerQuotientMk H))

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] hG in
/-- **The degrees of `f^H`**: `d_L [f^H] = d_{L̃}[f]` for a subgroup `L` of `WH = NH/H` with
preimage `L̃` in `NH`. -/
theorem stemDegreeOver_weylFixed (H : Subgroup G) {V : ComplexRep G} (hV : V ∈ continuous G)
    {U : ComplexRep (NormalizerQuotient H)} (hU : U ∈ continuous (NormalizerQuotient H))
    {ι : U →ₗ[ℂ] V} (hι : IsFixedRep H.normalizerQuotientMk ι) {f : SphereSelfMap G V}
    {f₀ : SphereSelfMap (NormalizerQuotient H) U}
    (h : ∀ u, OnePoint.map ι (f₀.1 u) = f.1 (OnePoint.map ι u))
    (L : Subgroup (NormalizerQuotient H)) :
    stemDegreeOver (continuous _) L (stemClassOver hU f₀) =
      stemDegreeOver (continuous G) (weylPreimage H L) (stemClassOver hV f) :=
  IsFixedRep.stemDegreeOver_eq (α := (Subgroup.normalizer (H : Set G)).subtype)
    H.normalizerQuotientMk_surjective hU hV ⟨hι.injective, hι.map_smul, hι.exists_eq⟩ h L

/-- **The fixed points and the Burnside rings**: let `H` be a closed subgroup of a compact Lie group
`G`, and let `ι : U → V` identify the representation `U` of `WH = NH/H` with `V^H`. If the map
`f₀ : S^U → S^U` is the restriction of `f : S^V → S^V` to `(S^V)^H`, then the image of `[f₀]` in
`A(WH)` is the image of `[f]` under `ω₀ᴳ → A(G) → A(WH)`, where the second map is
`[X] ↦ [X^H]`. -/
theorem stemToBurnside_fixedPoints (H : SubgroupSpace G) {V : ComplexRep G}
    (hV : V ∈ continuous G) {U : ComplexRep (NormalizerQuotient H.toSubgroup)}
    (hU : U ∈ continuous (NormalizerQuotient H.toSubgroup)) {ι : U →ₗ[ℂ] V}
    (hι : IsFixedRep H.toSubgroup.normalizerQuotientMk ι) {f : SphereSelfMap G V}
    {f₀ : SphereSelfMap (NormalizerQuotient H.toSubgroup) U}
    (h : ∀ u, OnePoint.map ι (f₀.1 u) = f.1 (OnePoint.map ι u)) :
    stemToBurnside (NormalizerQuotient H.toSubgroup) (stemClassOver hU f₀) =
      LieBurnsideRing.weylFixed H (stemToBurnside G (stemClassOver hV f)) :=
  LieBurnsideRing.ext_mark fun L ↦ by
    rw [mark_stemToBurnside, stemDegreeOver_weylFixed H.toSubgroup hV hU hι h,
      LieBurnsideRing.mark_weylFixed]
    rfl

end Burnside

end TopComb
