module

public import TopComb.EquivariantHomotopy.StableStemInduction.InductionIndex
public import TopComb.EquivariantHomotopy.StableStemInduction.StemFixedPoints
public import TopComb.EquivariantHomotopy.StableStemInduction.StemMulInduction

/-!
# Chapter IV, Section 2: maps between the rings of stable self-maps of `S⁰`

T. tom Dieck, *Transformation Groups*, IV §2, pp. 244–245, for a finite group `G`. The ring `A(G)`
is the Burnside ring `TopComb.BurnsideRing G` of finite `G`-sets, `ω₀ᴳ` is `TopComb.StableStem G`,
and the isomorphism `I_G : A(G) ≅ ω₀ᴳ` is `TopComb.burnsideStemEquiv G`.

* `TomDieck.restriction_index_IV_2_hom`: the restriction `α^* : ω₀ᴳ → ω₀ᴷ` along a homomorphism
  `α : K → G`, and `α^* I_G = I_K α^*` with `α^*` of (2.12).
* `TomDieck.fixedPoints_index_IV_2`: the homomorphism `ω₀ᴳ → ω₀^{WH}`, `[f] ↦ [f^H]`, and its
  comparison with (2.13).
* `TomDieck.display_IV_2_15`: the extension homomorphism `ẽ : ω₀ᴴ → ω₀ᴳ` and `I_G e = ẽ I_H`.
* `TomDieck.exercise_I_4_14_8` (p. 37): the smash product `⋀_{gH} (gH ×_H X)` as a pointed
  `G`-space, and `(m V)^c ≅ ⋀_{gH} (gH ×_H V^c)`.
* `TomDieck.display_IV_2_17`: the multiplicative induction `m̃ : ω₀ᴴ → ω₀ᴳ` and `I_G m = m̃ I_H`.
* `TomDieck.exercise_IV_2_22_7`, `TomDieck.exercise_IV_2_22_8`: Exercises 7 and 8 of (2.22).
-/

@[expose] public section

noncomputable section

open TopComb MulAction OnePoint

namespace TomDieck

attribute [local instance] realSMulCommClass_of_complex

/-! ### The analogues of (2.12) and (2.13) -/

/-- **`I_G` and the restriction (2.12)** (p. 244), for a homomorphism `α : K → G` of finite groups.
For a representation `V` of `G` let `α^*V` be the representation of `K` on `V` with
`k v = α(k) v`. There is exactly one map `α^* : ω₀ᴳ → ω₀ᴷ` which sends the class of a pointed
`G`-map `f : S^V → S^V` to the class of the same map, considered as a `K`-map of the sphere of
`α^*V`. It is a homomorphism of rings, it satisfies `α^*(I_G(x)) = I_K(α^*(x))` for `x ∈ A(G)`, and
`d_L(α^* z) = d_{α(L)}(z)`. -/
theorem restriction_index_IV_2_hom {G K : Type} [Group G] [Finite G] [Group K] [Finite K]
    (α : K →* G) :
    ∃ r : StableStem G →+* StableStem K,
      (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
        [DistribMulAction G V] [SMulCommClass G ℂ V] (f : SphereSelfMap G V),
        r (stemClass f) = stemClass (SphereSelfMap.pullback α f)) ∧
      (∀ x : BurnsideRing G,
        r (burnsideStemEquiv G x) = burnsideStemEquiv K (BurnsideRing.res α x)) ∧
      (∀ (L : Subgroup K) (z : StableStem G), stemDegree L (r z) = stemDegree (L.map α) z) ∧
      ∀ r' : StableStem G → StableStem K,
        (∀ (M : ComplexModule G) (f : SphereSelfMap G M.Space),
          r' (stemClass f) = stemClass (SphereSelfMap.pullback α f)) → r' = r := by
  refine ⟨stemPullback α, fun V _ _ _ _ _ f ↦ stemPullback_stemClass α f,
    stemPullback_burnsideStemEquiv α, stemDegree_stemPullback α, fun r' h ↦ funext fun z ↦ ?_⟩
  obtain ⟨M, f, rfl⟩ := exists_stemClass_eq z
  rw [h, stemPullback_stemClass]

/-- **`I_G` and the fixed points (2.13)** (p. 244), for a subgroup `H` of a finite group `G` with
Weyl group `WH = NH/H`. For a representation `V` of `G` the group `WH` acts on `V^H`; an injective
linear map `ι : U → V` with image `V^H` and `ι(nH · u) = n ι(u)`, for `n ∈ NH`, identifies a
representation `U` of `WH` with `V^H` (`TopComb.IsFixedRep`). There is exactly one map
`Φ : ω₀ᴳ → ω₀^{WH}`, `[f] ↦ [f^H]`: it sends the class of a pointed `G`-map `f : S^V → S^V` to the
class of the pointed `WH`-map `f₀ : S^U → S^U` with `ι f₀ = f ι`. Such `U`, `ι` and `f₀` exist for
all `f`. The map `Φ` is a homomorphism of rings, it satisfies `Φ(I_G(x)) = I_{WH}(x^H)`, where
`x ↦ x^H` is the homomorphism `A(G) → A(WH)` of (2.13), and `d_L(Φ(z)) = d_{L̃}(z)` for a
subgroup `L` of `WH` with preimage `L̃` in `NH`. -/
theorem fixedPoints_index_IV_2 {G : Type} [Group G] [Finite G] (H : Subgroup G) :
    ∃ Φ : StableStem G →+* StableStem H.WeylGroup,
      (∀ (U V : Type) [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
        [DistribMulAction H.WeylGroup U] [SMulCommClass H.WeylGroup ℂ U] [NormedAddCommGroup V]
        [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
        (ι : U →ₗ[ℂ] V), IsFixedRep H.normalizerQuotientMk ι →
        ∀ (f : SphereSelfMap G V) (f₀ : SphereSelfMap H.WeylGroup U),
          (∀ u, OnePoint.map ι (f₀.1 u) = f.1 (OnePoint.map ι u)) →
            Φ (stemClass f) = stemClass f₀) ∧
      (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
        [DistribMulAction G V] [SMulCommClass G ℂ V] (f : SphereSelfMap G V),
        ∃ (M : ComplexModule H.WeylGroup) (ι : M.Space →ₗ[ℂ] V)
          (f₀ : SphereSelfMap H.WeylGroup M.Space), IsFixedRep H.normalizerQuotientMk ι ∧
            ∀ u, OnePoint.map ι (f₀.1 u) = f.1 (OnePoint.map ι u)) ∧
      (∀ x : BurnsideRing G, Φ (burnsideStemEquiv G x) =
        burnsideStemEquiv H.WeylGroup (BurnsideRing.fixedPointHom H x)) ∧
      (∀ (L : Subgroup H.WeylGroup) (z : StableStem G),
        stemDegree L (Φ z) = stemDegree (weylPreimage H L) z) ∧
      ∀ Φ' : StableStem G → StableStem H.WeylGroup,
        (∀ (M : ComplexModule G) (N : ComplexModule H.WeylGroup) (ι : N.Space →ₗ[ℂ] M.Space),
          IsFixedRep H.normalizerQuotientMk ι →
          ∀ (f : SphereSelfMap G M.Space) (f₀ : SphereSelfMap H.WeylGroup N.Space),
            (∀ u, OnePoint.map ι (f₀.1 u) = f.1 (OnePoint.map ι u)) →
              Φ' (stemClass f) = stemClass f₀) → Φ' = Φ := by
  have hex (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      [DistribMulAction G V] [SMulCommClass G ℂ V] (f : SphereSelfMap G V) :
      ∃ (M : ComplexModule H.WeylGroup) (ι : M.Space →ₗ[ℂ] V)
        (f₀ : SphereSelfMap H.WeylGroup M.Space), IsFixedRep H.normalizerQuotientMk ι ∧
          ∀ u, OnePoint.map ι (f₀.1 u) = f.1 (OnePoint.map ι u) := by
    obtain ⟨M, ι, hι⟩ := exists_fixedRep H.normalizerQuotientMk_surjective V
    exact ⟨M, ι, hι.sphereMap H.normalizerQuotientMk_surjective (f.res _), hι,
      hι.map_sphereMap H.normalizerQuotientMk_surjective (f.res _)⟩
  refine ⟨stemFixedPoints H, fun U V _ _ _ _ _ _ _ _ _ _ ι hι f f₀ h ↦
    stemFixedPoints_stemClass H hι h, fun V _ _ _ _ _ f ↦ hex V f,
    stemFixedPoints_burnsideStemEquiv H, stemDegree_stemFixedPoints H,
    fun Φ' h ↦ funext fun z ↦ ?_⟩
  obtain ⟨M, f, rfl⟩ := exists_stemClass_eq z
  obtain ⟨N, ι, f₀, hι, hf⟩ := hex M.Space f
  rw [h M N ι hι f f₀ hf, stemFixedPoints_stemClass H hι hf]

/-! ### (2.15): the extension homomorphism -/

/-- **IV.(2.15)** (p. 244) for a subgroup `H` of a finite group `G`. The pointed `G`-space `G/H⁺` is
written `G₊ ∧_H S⁰`. There is exactly one map `ẽ : ω₀ᴴ → ω₀ᴳ` with the following property: if `z`
corresponds under the isomorphism `ω₀ᴳ(G/H⁺; S⁰) ≅ ω₀ᴴ` of II.(6.9) to the class of
`F : S^V ∧ G/H⁺ → S^V ∧ S⁰`, then `ẽ z` is the class of the composition of the transfer map
`S^{A ⊕ V} ∧ S⁰ → S^{A ⊕ V} ∧ G/H⁺`, `A = ℂ^{G/H}`, with the suspension `id ∧ F`. It is a
homomorphism of groups, it satisfies `I_G(e(x)) = ẽ(I_H(x))` for `x ∈ A(H)`, and
`d_K(ẽ z) = ∑ d_{g⁻¹Kg}(z)`, the sum over the elements `gH` of `(G/H)^K`. -/
theorem display_IV_2_15 {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (H : Subgroup G) :
    ∃ e : StableStem H →+ StableStem G,
      (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
        [DistribMulAction G V] [SMulCommClass G ℂ V] (F : PointedEquivariantMap G
          (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := (∞ : SphereZero G))))
          (RepSuspension G V (smul_infty_sphereZero G)) Smash.base Smash.base),
        e ((subgroupStemEquiv H).symm (StableClasses.inducedEquiv (stableClass (.mk F)))) =
          stableClass (.mk ((stabMap ((LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ)
            (fun _ _ ↦ rfl) F).comp (orbitTransferMap H V)))) ∧
      (∀ x : BurnsideRing H,
        burnsideStemEquiv G (BurnsideRing.ind H x) = e (burnsideStemEquiv H x)) ∧
      (∀ (K : Subgroup G) (z : StableStem H), stemDegree K (e z) =
        ∑ᶠ c : fixedPointsSet K (G ⧸ H), stemDegree (conjInter H K c.1) z) ∧
      ∀ e' : StableStem H → StableStem G,
        (∀ (M : ComplexModule G) (F : PointedEquivariantMap G
          (RepSuspension G M.Space (PointedInduced.smul_base (H := H) (x₀ := (∞ : SphereZero G))))
          (RepSuspension G M.Space (smul_infty_sphereZero G)) Smash.base Smash.base),
          e' ((subgroupStemEquiv H).symm (StableClasses.inducedEquiv (stableClass (.mk F)))) =
            stableClass (.mk ((stabMap
              ((LinearEquiv.refl ℂ (OrbitRep H × M.Space)).restrictScalars ℝ)
              (fun _ _ ↦ rfl) F).comp (orbitTransferMap H M.Space)))) → e' = e := by
  refine ⟨stemInduction H, fun V _ _ _ _ _ F ↦ stemInduction_inducedEquiv H F,
    fun x ↦ (stemInduction_burnsideStemHom H x).symm, fun K z ↦ ?_, fun e' h ↦ funext fun z ↦ ?_⟩
  · let _ := Fintype.ofFinite (fixedPointsSet K (G ⧸ H))
    rw [stemDegree_stemInduction, finsum_eq_sum_of_fintype]
  · obtain ⟨y, rfl⟩ := (subgroupStemEquiv H).symm.surjective z
    obtain ⟨w, rfl⟩ := (StableClasses.inducedEquiv
      (hx₀ := resFix H (smul_infty_sphereZero G)) (hy₀ := smul_infty_sphereZero G)).surjective y
    obtain ⟨M, c, rfl⟩ := exists_stableClass_eq w
    induction c using Quotient.inductionOn with
    | h F => exact (h M F).trans (stemInduction_inducedEquiv H F).symm

/-! ### I.(4.14), Exercise 8: multiplicative induction of pointed spaces -/

section SmashInduction

universe u v

/-- **I.(4.14), Exercise 8** (p. 37). Let `H` be a closed subgroup of finite index of a locally
compact group `G`.

For a pointed `H`-space `X` the smash product `⋀_{gH} (gH ×_H X)` is the quotient of the space
`m X = Hom_H(G, X)`, which is the product of the spaces `gH ×_H X`, in which the points with at
least one coordinate `x₀` are identified to one point. The action of `G` on `m X` induces a
continuous action of `G` on this quotient, and the base point is fixed.

If `V^c` is the one-point compactification of a representation space `V` of `H`, then
`(m V)^c ≅ ⋀_{gH} (gH ×_H V^c)` as pointed `G`-spaces.

A pointed `H`-map `f : X → Y` induces a pointed `G`-map `⋀ f` with `⋀ f [y] = [f ∘ y]`, and taking
homotopies yields a map `[X, Y]⁰_H → [⋀ (gH ×_H X), ⋀ (gH ×_H Y)]⁰_G`. -/
theorem exercise_I_4_14_8 {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (H : Subgroup G) [H.FiniteIndex] (hH : IsClosed (H : Set G)) :
    (∀ (X : Type v) [TopologicalSpace X] [MulAction H X] [ContinuousSMul H X] (x₀ : X),
      (∀ h : H, h • x₀ = x₀) →
        ContinuousSMul G (SmashInduced H x₀) ∧
        (∃ c : Coinduced H X ≃ₜ (Coinduced.RightCosets H → X),
          IsCollapse (fun z ↦ SmashInduced.mk x₀ (c.symm z)) {z | ∃ q, z q = x₀}
            (SmashInduced.base H x₀)) ∧
        (∀ (g : G) (y : Coinduced H X),
          g • SmashInduced.mk x₀ y = SmashInduced.mk x₀ (g • y)) ∧
        ∀ g : G, g • SmashInduced.base H x₀ = SmashInduced.base H x₀) ∧
    (∀ (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [DistribMulAction H V] [SMulCommClass H ℝ V] [ContinuousSMul H V],
      ∃ e : OnePoint (Coinduced H V) ≃ₜ SmashInduced H (∞ : OnePoint V),
        e ∞ = SmashInduced.base H ∞ ∧ (∀ (g : G) z, e (g • z) = g • e z) ∧
        ∀ v : Coinduced H V, e v = SmashInduced.mk ∞ (coindToOnePoint v)) ∧
    ∀ (X Y : Type v) [TopologicalSpace X] [MulAction H X] [ContinuousSMul H X]
      [TopologicalSpace Y] [MulAction H Y] [ContinuousSMul H Y] (x₀ : X) (y₀ : Y)
      (hx₀ : ∀ h : H, h • x₀ = x₀),
      (∀ (f : PointedEquivariantMap H X Y x₀ y₀) (y : Coinduced H X),
        (SmashInduced.map hx₀ f).1 (SmashInduced.mk x₀ y) =
          SmashInduced.mk y₀ (SmashInduced.post f.1 f.1.map_smul y)) ∧
      ∃ F : PointedEquivariantHomotopyClasses H X Y x₀ y₀ →
          PointedEquivariantHomotopyClasses G (SmashInduced H x₀) (SmashInduced H y₀)
            (SmashInduced.base H x₀) (SmashInduced.base H y₀),
        ∀ f, F (.mk f) = .mk (SmashInduced.map hx₀ f) := by
  refine ⟨fun X _ _ _ x₀ hx₀ ↦ ⟨?_, ⟨Coinduced.homeomorphCoords, ?_⟩, SmashInduced.smul_mk,
    SmashInduced.smul_base⟩, fun V _ _ _ _ _ _ ↦ ?_, fun X Y _ _ _ _ _ _ x₀ y₀ hx₀ ↦
    ⟨SmashInduced.map_mk hx₀, SmashInduced.classesMap hx₀, SmashInduced.classesMap_mk hx₀⟩⟩
  · have := Coinduced.continuousSMul (X := X)
      (Subgroup.isOpen_of_isClosed_of_finiteIndex H hH)
    exact inferInstanceAs (ContinuousSMul G (Collapse (smashInducedWedge H x₀)))
  · exact SmashInduced.isCollapse_mk_coords hx₀
  · have := FiniteDimensional.proper_real V
    exact ⟨onePointCoinducedHomeomorph H V, onePointCoinducedHomeomorph_infty,
      onePointCoinducedHomeomorph_smul, onePointCoinducedHomeomorph_coe⟩

end SmashInduction

/-! ### (2.17): multiplicative induction -/

/-- **(2.17)** (p. 245). Let `H` be a subgroup of a finite group `G`. For a complex representation
`V` of `H` let `m V = Hom_H(G, V)` be the induced representation of `G`. A pointed `H`-map
`f : S^V → S^V` induces, by I.(4.14), Exercise 8, the pointed `G`-map `⋀ f` of
`⋀_{gH} (gH ×_H S^V) ≅ S^{m V}`; let `m f : S^{m V} → S^{m V}` be this map. There is exactly one map
`m̃ : ω₀ᴴ → ω₀ᴳ` with `m̃[f] = [m f]`, and **`I_G m = m̃ I_H`**, where `m : A(H) → A(G)` is the
multiplicative induction of (2.16). The map `m̃` preserves products and the unit, and
`d_K(m̃ z) = ∏_ω d_{H_ω}(z)` for a subgroup `K` of `G`, the product over the orbits `ω` of `H` on
`G/K`, where `H_ω` is the stabilizer in `H` of a point of `ω`. -/
theorem display_IV_2_17 {G : Type} [Group G] [Finite G] (H : Subgroup G) :
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      [DistribMulAction H V] [SMulCommClass H ℂ V],
      ∃ e : OnePoint (MulIndRep H V) ≃ₜ SmashInduced H (∞ : OnePoint V),
        e ∞ = SmashInduced.base H ∞ ∧ (∀ (g : G) z, e (g • z) = g • e z) ∧
        (∀ v : MulIndRep H V, e v = SmashInduced.mk ∞ v.toSphere) ∧
        ∀ (f : SphereSelfMap H V) (z : OnePoint (MulIndRep H V)),
          e ((mulIndSphereMap f).1 z) = (SmashInduced.map onePoint_smul_infty f).1 (e z)) ∧
    ∃ m : StableStem H →* StableStem G,
      (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
        [DistribMulAction H V] [SMulCommClass H ℂ V] (f : SphereSelfMap H V),
        m (stemClass f) = stemClass (mulIndSphereMap f)) ∧
      (∀ x : BurnsideRing H,
        burnsideStemEquiv G (BurnsideRing.mulInd H x) = m (burnsideStemEquiv H x)) ∧
      (∀ (K : Subgroup G) (z : StableStem H), stemDegree K (m z) =
        ∏ᶠ ω : orbitRel.Quotient H (G ⧸ K), stemDegree (stabilizer H ω.out) z) ∧
      ∀ m' : StableStem H → StableStem G,
        (∀ (M : ComplexModule H) (f : SphereSelfMap H M.Space),
          m' (stemClass f) = stemClass (mulIndSphereMap f)) → m' = m := by
  refine ⟨fun V _ _ _ _ _ ↦ ⟨mulIndSphereHomeomorph H V, mulIndSphereHomeomorph_infty,
    mulIndSphereHomeomorph_smul, mulIndSphereHomeomorph_coe, fun f z ↦
      (mulIndSphereHomeomorph H V).apply_symm_apply _⟩, stemMulIndHom H,
    fun V _ _ _ _ _ f ↦ stemMulInd_stemClass H f,
    fun x ↦ (stemMulInd_burnsideStemEquiv H x).symm, fun K z ↦ stemDegree_stemMulInd H K z,
    fun m' h ↦ funext fun z ↦ ?_⟩
  obtain ⟨M, f, rfl⟩ := exists_stemClass_eq z
  exact (h M f).trans (stemMulInd_stemClass H f).symm

/-! ### (2.22), Exercises 7 and 8 -/

/-- **(2.22), Exercise 7** (p. 248): the relations (2.15) and (2.17), `I_G e = ẽ I_H` and
`I_G m = m̃ I_H`, for a subgroup `H` of a finite group `G`. The maps `ẽ` (`TopComb.stemInduction`)
and `m̃` (`TopComb.stemMulInd`) are described in `TomDieck.display_IV_2_15` and
`TomDieck.display_IV_2_17`. -/
theorem exercise_IV_2_22_7 {G : Type} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] (H : Subgroup G) (x : BurnsideRing H) :
    burnsideStemEquiv G (BurnsideRing.ind H x) = stemInduction H (burnsideStemEquiv H x) ∧
      burnsideStemEquiv G (BurnsideRing.mulInd H x) = stemMulInd H (burnsideStemEquiv H x) :=
  ⟨(stemInduction_burnsideStemHom H x).symm, (stemMulInd_burnsideStemEquiv H x).symm⟩

/-- **(2.22), Exercise 8** (p. 248): `m_H^G(X) = Hom_H(G, X)` is a `G`-ENR if `X` is an `H`-ENR, for
a closed subgroup `H` of finite index of a compact group `G`. -/
theorem exercise_IV_2_22_8 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (H : Subgroup G) [H.FiniteIndex] (hH : IsClosed (H : Set G)) {X : Type*}
    [TopologicalSpace X] [MulAction H X] (hX : IsGENR H X) : IsGENR G (Coinduced H X) :=
  hX.coinduced (Subgroup.isOpen_of_isClosed_of_finiteIndex H hH)

end TomDieck
