module

public import TopComb.EquivariantHomotopy.StableStemLie.Operations

/-!
# Chapter IV, Section 2: maps between the rings of stable self-maps of `S⁰` for compact Lie groups

T. tom Dieck, *Transformation Groups*, IV §2, pp. 243–245, for a compact Lie group `G`: the
isomorphisms `I_G : A(G) ≅ ω₀ᴳ` of II.(8.4) are compatible with the maps (2.12), (2.13) and (2.17)
and their analogues for the groups `ω₀ᴳ`. The case of finite groups is in
`TomDieck.ChapterIV.Section2StemMaps`; the maps between the Burnside rings are in
`TomDieck.ChapterIV.Section2LieGroups`.

* `ω₀ᴳ` is `TopComb.StableStemOver (AdmissibleReps.continuous G)`, the ring of stable self-maps of
  `S⁰` over the continuous complex representations of `G`. The class of a pointed `G`-map
  `f : S^V → S^V` is `stemClassOver hV f`, where `hV` states that `V` is continuous. The
  homomorphism `d_H : ω₀ᴳ → ℤ` is `TopComb.stemDegreeOver (AdmissibleReps.continuous G) H`.
* `A(G)` is `TopComb.LieBurnsideRing G`, `φ_H` is `LieBurnsideRing.mark H`, and `I_G` is
  `TopComb.burnsideStemEquivLie G`, see `TomDieck.display_II_8_4_ring_lie`.
* For a homomorphism `α : K → G` the representation `α^*V` is `V.inflated α`, and
  `SphereSelfMap.pullback α f` is `f` as a `K`-map.
* `WH = NH/H` is `NormalizerQuotient H`; `TopComb.IsFixedRep` states that a linear map
  `ι : U → V` identifies the representation `U` of `WH` with `V^H`.
* For a subgroup `K` of finite index and a representation `V` of `K`, `V.finiteIndex K` is the
  representation `m V = Hom_K(G, V)`, and `finiteIndexSphereMap f` is `m f : S^{m V} → S^{m V}`.
-/

@[expose] public section

noncomputable section

open MulAction OnePoint TopComb TopComb.AdmissibleReps TopComb.LieBurnsideRing
open TopComb.StableStemOver (resRingHomContinuous discreteRingEquiv)

namespace TomDieck

attribute [local instance] realSMulCommClass_of_complex

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **`d_H I_G = φ_H`** (p. 244) for each closed subgroup `H` of a compact Lie group `G`. For a
continuous complex representation `V` with `V^H ≠ 0` for all `H`, a pointed `G`-map `f : S^V → S^V`
represents `I_G(x)` if and only if `deg f^H = φ_H(x)` for all closed subgroups `H`. This is the
relation `HasMarkDegrees x f` of `TomDieck.index_IV_2_lie`. -/
theorem index_IV_2_stable_lie (x : LieBurnsideRing G) :
    (∀ H : SubgroupSpace G,
      stemDegreeOver (continuous G) H.toSubgroup (burnsideStemEquivLie G x) = mark H x) ∧
    ∀ (V : ComplexRep G) (hV : V ∈ continuous G),
      (∀ H : SubgroupSpace G, 0 < Module.finrank ℝ (repFixed V H.toSubgroup)) →
      ∀ f : SphereSelfMap G V, (HasMarkDegrees x f ↔
        ∀ H : SubgroupSpace G, sphereFixedDegree f H.toSubgroup = mark H x) ∧
        (HasMarkDegrees x f ↔ burnsideStemEquivLie G x = stemClassOver hV f) :=
  ⟨fun H ↦ stemDegreeOver_burnsideStemEquivLie H x, fun _ hV h f ↦
    ⟨⟨fun hx H ↦ (hx H).2, fun hx H ↦ ⟨h H, hx H⟩⟩,
      hasMarkDegrees_iff_burnsideStemEquivLie_eq hV h x f⟩⟩

/-- **`I_G` and the restriction (2.12)** (p. 244), for a continuous homomorphism `α : K → G` of
compact Lie groups. There is exactly one map `α^* : ω₀ᴳ → ω₀ᴷ` which sends the class of a pointed
`G`-map `f : S^V → S^V` to the class of the same map, considered as a `K`-map of the sphere of
`α^*V`. It is a homomorphism of rings, it satisfies **`α^*(I_G(x)) = I_K(α^*(x))`** for `x ∈ A(G)`,
and `d_L(α^* z) = d_{α(L)}(z)`. -/
theorem restriction_index_IV_2_stable_lie {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    [Fact (TopologicalGroup.IsFiniteDimRealLieGroup K)] (α : K →* G) (hα : Continuous α) :
    ∃ r : StableStemOver (continuous G) →+* StableStemOver (continuous K),
      (∀ (V : ComplexRep G) (hV : V ∈ continuous G) (hV' : V.inflated α ∈ continuous K)
        (f : SphereSelfMap G V),
        r (stemClassOver hV f) = stemClassOver hV' (SphereSelfMap.pullback (V := V) α f)) ∧
      (∀ V ∈ continuous G, V.inflated α ∈ continuous K) ∧
      (∀ x : LieBurnsideRing G,
        r (burnsideStemEquivLie G x) = burnsideStemEquivLie K (res α hα x)) ∧
      (∀ (L : Subgroup K) (z : StableStemOver (continuous G)),
        stemDegreeOver (continuous K) L (r z) = stemDegreeOver (continuous G) (L.map α) z) ∧
      ∀ r' : StableStemOver (continuous G) → StableStemOver (continuous K),
        (∀ (V : ComplexRep G) (hV : V ∈ continuous G) (hV' : V.inflated α ∈ continuous K)
          (f : SphereSelfMap G V),
          r' (stemClassOver hV f) = stemClassOver hV' (SphereSelfMap.pullback (V := V) α f)) →
        r' = r := by
  refine ⟨resRingHomContinuous α hα, fun V hV _ f ↦ resRingHomContinuous_stemClassOver α hα hV f,
    fun V hV ↦ inflated_mem_continuous α hα hV, resRingHomContinuous_burnsideStemEquivLie α hα,
    stemDegreeOver_resRingHomContinuous α hα, fun r' h ↦ funext fun z ↦ ?_⟩
  induction z using stemClassOver_induction with | _ V hV f
  rw [h V hV (inflated_mem_continuous α hα hV), resRingHomContinuous_stemClassOver]

/-- **`I_G` and the fixed points (2.13)** (p. 244), for a closed subgroup `H` of a compact Lie group
`G` with Weyl group `WH = NH/H`. For a continuous representation `V` of `G` the group `WH` acts on
`V^H`; let the injective linear map `ι : U → V` identify the representation `U` of `WH` with `V^H`.
There is exactly one map `Φ : ω₀ᴳ → ω₀^{WH}`, `[f] ↦ [f^H]`: it sends the class of a pointed
`G`-map `f : S^V → S^V` to the class of the pointed `WH`-map `f₀ : S^U → S^U` with `ι f₀ = f ι`.
Such `U`, `ι` and `f₀` exist for all `f`, and `U` is always continuous. The map `Φ` is a
homomorphism of rings, it satisfies **`Φ(I_G(x)) = I_{WH}(φ̃_H(x))`** for the homomorphism
`φ̃_H : A(G) → A(WH)`, `[X] ↦ [X^H]`, of (2.13), and `d_L(Φ(z)) = d_{L̃}(z)` for a closed subgroup
`L` of `WH` with preimage `L̃` in `NH`. -/
theorem fixedPoints_index_IV_2_stable_lie (H : SubgroupSpace G) :
    ∃ Φ : StableStemOver (continuous G) →+*
        StableStemOver (continuous (NormalizerQuotient H.toSubgroup)),
      (∀ (V : ComplexRep G) (hV : V ∈ continuous G)
        (U : ComplexRep (NormalizerQuotient H.toSubgroup)) (hU : U ∈ continuous _)
        (ι : U →ₗ[ℂ] V), IsFixedRep H.toSubgroup.normalizerQuotientMk ι →
        ∀ (f : SphereSelfMap G V) (f₀ : SphereSelfMap (NormalizerQuotient H.toSubgroup) U),
          (∀ u, OnePoint.map ι (f₀.1 u) = f.1 (OnePoint.map ι u)) →
            Φ (stemClassOver hV f) = stemClassOver hU f₀) ∧
      (∀ V ∈ continuous G, ∀ f : SphereSelfMap G V,
        ∃ U ∈ continuous (NormalizerQuotient H.toSubgroup), ∃ (ι : U →ₗ[ℂ] V)
          (f₀ : SphereSelfMap (NormalizerQuotient H.toSubgroup) U),
          IsFixedRep H.toSubgroup.normalizerQuotientMk ι ∧
            ∀ u, OnePoint.map ι (f₀.1 u) = f.1 (OnePoint.map ι u)) ∧
      (∀ V ∈ continuous G, ∀ (U : ComplexRep (NormalizerQuotient H.toSubgroup)) (ι : U →ₗ[ℂ] V),
        IsFixedRep H.toSubgroup.normalizerQuotientMk ι → U ∈ continuous _) ∧
      (∀ x : LieBurnsideRing G, Φ (burnsideStemEquivLie G x) =
        burnsideStemEquivLie (NormalizerQuotient H.toSubgroup) (weylFixed H x)) ∧
      (∀ (L : SubgroupSpace (NormalizerQuotient H.toSubgroup))
        (z : StableStemOver (continuous G)),
        stemDegreeOver (continuous _) L.toSubgroup (Φ z) =
          stemDegreeOver (continuous G) (weylPreimage H.toSubgroup L.toSubgroup) z) ∧
      ∀ Φ' : StableStemOver (continuous G) →
          StableStemOver (continuous (NormalizerQuotient H.toSubgroup)),
        (∀ (V : ComplexRep G) (hV : V ∈ continuous G)
          (U : ComplexRep (NormalizerQuotient H.toSubgroup)) (hU : U ∈ continuous _)
          (ι : U →ₗ[ℂ] V), IsFixedRep H.toSubgroup.normalizerQuotientMk ι →
          ∀ (f : SphereSelfMap G V) (f₀ : SphereSelfMap (NormalizerQuotient H.toSubgroup) U),
            (∀ u, OnePoint.map ι (f₀.1 u) = f.1 (OnePoint.map ι u)) →
              Φ' (stemClassOver hV f) = stemClassOver hU f₀) → Φ' = Φ := by
  refine ⟨stemFixedPointsLie H,
    fun V hV U hU ι hι f f₀ h ↦ stemFixedPointsLie_stemClassOver H hV hU hι h,
    fun V hV f ↦ exists_weylFixedRep H hV f,
    fun V hV U ι hι ↦ weylFixedRep_mem_continuous H.toSubgroup hV hι,
    stemFixedPointsLie_burnsideStemEquivLie H, stemDegreeOver_stemFixedPointsLie H,
    fun Φ' h ↦ funext fun z ↦ ?_⟩
  induction z using stemClassOver_induction with | _ V hV f
  obtain ⟨U, hU, ι, f₀, hι, hf⟩ := exists_weylFixedRep H hV f
  rw [h V hV U hU ι hι f f₀ hf, stemFixedPointsLie_stemClassOver H hV hU hι hf]

/-- **(2.17)** (p. 245) for a closed subgroup `K` of finite index of a compact Lie group `G`. For a
continuous complex representation `V` of `K` let `m V = Hom_K(G, V)` be the induced representation
of `G`, which is continuous. A pointed `K`-map `f : S^V → S^V` induces the pointed `G`-map
`m f : S^{m V} → S^{m V}`, which on functions `y : G → S^V` is `y ↦ f ∘ y`. There is exactly one map
`m̃ : ω₀ᴷ → ω₀ᴳ` with `m̃[f] = [m f]`, and **`I_G m = m̃ I_K`**, where `m : A(K) → A(G)` is the
multiplicative induction of (2.16). The map `m̃` preserves products and the unit, and
`d_H(m̃ z) = ∏_ω d_{K_ω}(z)` for a closed subgroup `H` of `G`, the product over the orbits `ω` of
`K` on `G/H`, where `K_ω` is the stabilizer in `K` of a point of `ω`. -/
theorem display_IV_2_17_stable_lie (K : SubgroupSpace G) [K.toSubgroup.FiniteIndex] :
    (∀ (V : ComplexRep K.toSubgroup) (f : SphereSelfMap K.toSubgroup V)
      (y : Coinduced K.toSubgroup (OnePoint V)),
      (finiteIndexSphereMap f).1 (finiteIndexProj y) =
        finiteIndexProj (SmashInduced.post f.1 f.1.map_smul y)) ∧
    (∀ V ∈ continuous K.toSubgroup, V.finiteIndex K.toSubgroup ∈ continuous G) ∧
    ∃ m : StableStemOver (continuous K.toSubgroup) →* StableStemOver (continuous G),
      (∀ (V : ComplexRep K.toSubgroup) (hV : V ∈ continuous K.toSubgroup)
        (hV' : V.finiteIndex K.toSubgroup ∈ continuous G) (f : SphereSelfMap K.toSubgroup V),
        m (stemClassOver hV f) = stemClassOver hV' (finiteIndexSphereMap f)) ∧
      (∀ x : LieBurnsideRing K.toSubgroup,
        burnsideStemEquivLie G (mulInd K x) = m (burnsideStemEquivLie K.toSubgroup x)) ∧
      (∀ (H : SubgroupSpace G) (z : StableStemOver (continuous K.toSubgroup)),
        stemDegreeOver (continuous G) H.toSubgroup (m z) =
          ∏ᶠ ω : orbitRel.Quotient K.toSubgroup (G ⧸ H.toSubgroup),
            stemDegreeOver (continuous K.toSubgroup) (stabilizer K.toSubgroup ω.out) z) ∧
      ∀ m' : StableStemOver (continuous K.toSubgroup) → StableStemOver (continuous G),
        (∀ (V : ComplexRep K.toSubgroup) (hV : V ∈ continuous K.toSubgroup)
          (hV' : V.finiteIndex K.toSubgroup ∈ continuous G) (f : SphereSelfMap K.toSubgroup V),
          m' (stemClassOver hV f) = stemClassOver hV' (finiteIndexSphereMap f)) → m' = m := by
  refine ⟨fun V f ↦ finiteIndexSphereMap_proj f,
    fun V hV ↦ finiteIndex_mem_continuous K.isClosed_toSubgroup hV, stemMulIndLie K,
    fun V hV _ f ↦ stemMulIndLie_stemClassOver K hV f,
    fun x ↦ (stemMulIndLie_burnsideStemEquivLie K x).symm, stemDegreeOver_stemMulIndLie K,
    fun m' h ↦ funext fun z ↦ ?_⟩
  induction z using stemClassOver_induction with | _ V hV f
  exact (h V hV (finiteIndex_mem_continuous K.isClosed_toSubgroup hV) f).trans
    (stemMulIndLie_stemClassOver K hV f).symm

/-- **The comparison with the case of finite groups**: for a finite group `G` with the discrete
topology `ω₀ᴳ` is the ring `TopComb.StableStem G` formed with all complex representations, and the
maps of `restriction_index_IV_2_stable_lie`, `fixedPoints_index_IV_2_stable_lie` and
`display_IV_2_17_stable_lie` are those of `TomDieck.restriction_index_IV_2_hom`,
`TomDieck.fixedPoints_index_IV_2` and `TomDieck.display_IV_2_17`. -/
theorem finite_IV_2_stable_lie [Finite G] [DiscreteTopology G] :
    (∀ {K : Type} [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K] (α : K →* G)
      (z : StableStemOver (continuous G)), stemPullback α (discreteRingEquiv z) =
        discreteRingEquiv (resRingHomContinuous α continuous_of_discreteTopology z)) ∧
    (∀ (H : SubgroupSpace G) [DiscreteTopology (NormalizerQuotient H.toSubgroup)]
      (z : StableStemOver (continuous G)), stemFixedPoints H.toSubgroup (discreteRingEquiv z) =
        discreteRingEquiv (stemFixedPointsLie H z)) ∧
    ∀ (K : SubgroupSpace G) (z : StableStemOver (continuous K.toSubgroup)),
      stemMulInd K.toSubgroup (discreteRingEquiv z) = discreteRingEquiv (stemMulIndLie K z) :=
  ⟨stemPullback_discreteRingEquiv, stemFixedPoints_discreteRingEquiv,
    stemMulInd_discreteRingEquiv⟩

end TomDieck
