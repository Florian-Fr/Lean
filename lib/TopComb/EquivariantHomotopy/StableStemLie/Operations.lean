module

public import TopComb.EquivariantHomotopy.StableStemLie.BurnsideIso
public import TopComb.EquivariantHomotopy.StableStemLie.FiniteIndexDegrees
public import TopComb.EquivariantHomotopy.StableStemLie.OperationDegrees
public import TopComb.EquivariantHomotopy.StableStemInduction.StemMulInduction

/-!
# The isomorphisms `A(G) ≅ ω₀ᴳ` for compact Lie groups and operations

Let `G` be a compact Lie group and `I_G : A(G) ≅ ω₀ᴳ` the isomorphism of the Burnside ring with the
ring of stable self-maps of `S⁰` (`TopComb.burnsideStemEquivLie`). T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, pp. 244–245: the isomorphisms `I_G` are compatible with restrictions,
fixed point sets and multiplicative inductions.

* `TopComb.hasMarkDegrees_iff_burnsideStemEquivLie_eq`: `I_G(x) = [f]` if and only if
  `deg f^H = φ_H(x)` for all closed subgroups `H`.
* `TopComb.resRingHomContinuous_burnsideStemEquivLie`: `α^* I_G = I_K α^*` for a continuous
  homomorphism `α : K → G` of compact Lie groups.
* `TopComb.stemFixedPointsLie`: for a closed subgroup `H` with Weyl group `WH = NH/H` the
  homomorphism `Φ : ω₀ᴳ → ω₀^{WH}` with `Φ[f] = [f^H]`
  (`TopComb.stemFixedPointsLie_stemClassOver`). It satisfies `Φ I_G = I_{WH} φ̃_H`, where
  `φ̃_H : A(G) → A(WH)` is `[X] ↦ [X^H]`.
* `TopComb.stemMulIndLie`: for a closed subgroup `K` of finite index the multiplicative map
  `m̃ : ω₀ᴷ → ω₀ᴳ` with `m̃[f] = [m f]` (`TopComb.stemMulIndLie_stemClassOver`). It satisfies
  `I_G m = m̃ I_K`, where `m : A(K) → A(G)` is `[X] ↦ [Hom_K(G, X)]`.
* `TopComb.stemPullback_discreteRingEquiv`, `TopComb.stemFixedPoints_discreteRingEquiv`,
  `TopComb.stemMulInd_discreteRingEquiv`: the comparison with the maps for finite groups.

The maps `Φ` and `m̃` are defined by means of the isomorphisms `I`; that `f ↦ [f^H]` and
`f ↦ [m f]` depend only on the class of `f` in the ring over the continuous representations is a
consequence of the computation of the degrees.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti MulAction

namespace TopComb

open AdmissibleReps StableStemOver LieBurnsideRing

attribute [local instance] realSMulCommClass_of_complex

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-! ### Representatives of `I_G(x)` -/

/-- **`I_G(x) = [f]` in terms of degrees** (T. tom Dieck, *Transformation Groups*, p. 244): for a
continuous representation `V` with `V^H ≠ 0` for all closed subgroups `H` a pointed `G`-map
`f : S^V → S^V` represents `I_G(x)` if and only if `deg f^H = φ_H(x)` for all closed `H`. -/
theorem hasMarkDegrees_iff_burnsideStemEquivLie_eq {V : ComplexRep G} (hV : V ∈ continuous G)
    (h : ∀ H : SubgroupSpace G, 0 < finrank ℝ (repFixed V H.toSubgroup)) (x : LieBurnsideRing G)
    (f : SphereSelfMap G V) :
    HasMarkDegrees x f ↔ burnsideStemEquivLie G x = stemClassOver hV f := by
  refine ⟨fun hx ↦ stableStemLie_ext fun H ↦ ?_, fun hx H ↦ ⟨h H, ?_⟩⟩
  · rw [stemDegreeOver_burnsideStemEquivLie, stemDegreeOver_stemClassOver hV (h H), (hx H).2]
  · rw [← stemDegreeOver_stemClassOver hV (h H), ← hx, stemDegreeOver_burnsideStemEquivLie]

/-! ### Restriction -/

section Restriction

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space K] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup K)]

/-- **The isomorphisms `I_G` and the restriction** (T. tom Dieck, *Transformation Groups*, p. 244):
`α^*(I_G(x)) = I_K(α^*(x))` for `x ∈ A(G)` and a continuous homomorphism `α : K → G` of compact Lie
groups. -/
theorem resRingHomContinuous_burnsideStemEquivLie (α : K →* G) (hα : Continuous α)
    (x : LieBurnsideRing G) :
    resRingHomContinuous α hα (burnsideStemEquivLie G x) =
      burnsideStemEquivLie K (res α hα x) :=
  (burnsideStemEquivLie_eq_iff.2 (by
    rw [stemToBurnside_resRingHomContinuous, stemToBurnside_burnsideStemEquivLie])).symm

end Restriction

/-! ### Fixed points -/

section FixedPoints

variable (H : SubgroupSpace G)

/-- **The fixed point homomorphism** `Φ : ω₀ᴳ → ω₀^{WH}`, `[f] ↦ [f^H]`, for a closed subgroup `H`
of a compact Lie group `G` with Weyl group `WH = NH/H` (T. tom Dieck, *Transformation Groups*,
p. 244). -/
def stemFixedPointsLie :
    StableStemOver (continuous G) →+*
      StableStemOver (continuous (NormalizerQuotient H.toSubgroup)) :=
  ((burnsideStemEquivLie (NormalizerQuotient H.toSubgroup)).toRingHom.comp (weylFixed H)).comp
    (stemToBurnside G)

theorem stemFixedPointsLie_apply (z : StableStemOver (continuous G)) :
    stemFixedPointsLie H z = burnsideStemEquivLie (NormalizerQuotient H.toSubgroup)
      (weylFixed H (stemToBurnside G z)) := rfl

/-- **The fixed point homomorphism on representatives**: let `ι : U → V` identify the representation
`U` of `WH` with `V^H`, and let the pointed `WH`-map `f₀ : S^U → S^U` be the restriction of the
pointed `G`-map `f : S^V → S^V` to `(S^V)^H`. Then `Φ[f] = [f₀]`. -/
theorem stemFixedPointsLie_stemClassOver {V : ComplexRep G}
    (hV : V ∈ continuous G) {U : ComplexRep (NormalizerQuotient H.toSubgroup)}
    (hU : U ∈ continuous (NormalizerQuotient H.toSubgroup)) {ι : U →ₗ[ℂ] V}
    (hι : IsFixedRep H.toSubgroup.normalizerQuotientMk ι) {f : SphereSelfMap G V}
    {f₀ : SphereSelfMap (NormalizerQuotient H.toSubgroup) U}
    (h : ∀ u, OnePoint.map ι (f₀.1 u) = f.1 (OnePoint.map ι u)) :
    stemFixedPointsLie H (stemClassOver hV f) = stemClassOver hU f₀ :=
  burnsideStemEquivLie_eq_iff.2 (stemToBurnside_fixedPoints H hV hU hι h)

omit [CompactSpace G] [T2Space G] hG in
/-- For each continuous representation `V` of `G` and each pointed `G`-map `f : S^V → S^V` there are
a continuous representation `U` of `WH`, an identification `ι : U → V` with `V^H`, and a pointed
`WH`-map `f₀ : S^U → S^U` which is the restriction of `f` to `(S^V)^H`. -/
theorem exists_weylFixedRep {V : ComplexRep G} (hV : V ∈ continuous G) (f : SphereSelfMap G V) :
    ∃ U ∈ continuous (NormalizerQuotient H.toSubgroup), ∃ (ι : U →ₗ[ℂ] V)
      (f₀ : SphereSelfMap (NormalizerQuotient H.toSubgroup) U),
      IsFixedRep H.toSubgroup.normalizerQuotientMk ι ∧
        ∀ u, OnePoint.map ι (f₀.1 u) = f.1 (OnePoint.map ι u) := by
  obtain ⟨M, ι, hι⟩ := exists_fixedRep H.toSubgroup.normalizerQuotientMk_surjective V
  exact ⟨⟨M.Space⟩, weylFixedRep_mem_continuous H.toSubgroup hV hι, ι,
    hι.sphereMap H.toSubgroup.normalizerQuotientMk_surjective (f.res _), hι,
    hι.map_sphereMap H.toSubgroup.normalizerQuotientMk_surjective (f.res _)⟩

/-- **The isomorphisms `I_G` and the fixed points** (T. tom Dieck, *Transformation Groups*, p. 244):
`Φ(I_G(x)) = I_{WH}(φ̃_H(x))` for `x ∈ A(G)`, where `φ̃_H : A(G) → A(WH)` is `[X] ↦ [X^H]`. -/
theorem stemFixedPointsLie_burnsideStemEquivLie (x : LieBurnsideRing G) :
    stemFixedPointsLie H (burnsideStemEquivLie G x) =
      burnsideStemEquivLie (NormalizerQuotient H.toSubgroup) (weylFixed H x) := by
  rw [stemFixedPointsLie_apply, stemToBurnside_burnsideStemEquivLie]

/-- **The degrees of `Φ(z)`**: `d_L(Φ(z)) = d_{L̃}(z)` for a closed subgroup `L` of `WH` with
preimage `L̃` in `NH`. -/
theorem stemDegreeOver_stemFixedPointsLie
    (L : SubgroupSpace (NormalizerQuotient H.toSubgroup)) (z : StableStemOver (continuous G)) :
    stemDegreeOver (continuous _) L.toSubgroup (stemFixedPointsLie H z) =
      stemDegreeOver (continuous G) (weylPreimageSpace H L).toSubgroup z := by
  rw [stemFixedPointsLie_apply, stemDegreeOver_burnsideStemEquivLie, mark_weylFixed,
    mark_stemToBurnside]

end FixedPoints

/-! ### Multiplicative induction -/

section MulInd

variable (K : SubgroupSpace G) [K.toSubgroup.FiniteIndex]

/-- **The multiplicative induction** `m̃ : ω₀ᴷ → ω₀ᴳ`, `[f] ↦ [m f]`, for a closed subgroup `K` of
finite index of a compact Lie group `G` (T. tom Dieck, *Transformation Groups*, IV.(2.17), p. 245).
It is a homomorphism of multiplicative monoids. -/
def stemMulIndLie :
    StableStemOver (continuous K.toSubgroup) →* StableStemOver (continuous G) where
  toFun z := burnsideStemEquivLie G (mulInd K (stemToBurnside K.toSubgroup z))
  map_one' := by rw [map_one, mulInd_one, map_one]
  map_mul' z w := by rw [map_mul, mulInd_mul, map_mul]

theorem stemMulIndLie_apply (z : StableStemOver (continuous K.toSubgroup)) :
    stemMulIndLie K z =
      burnsideStemEquivLie G (mulInd K (stemToBurnside K.toSubgroup z)) := rfl

/-- **The multiplicative induction on representatives**: `m̃[f] = [m f]` for a pointed `K`-map
`f : S^V → S^V`, where `m f : S^{m V} → S^{m V}` is the induced `G`-map of the sphere of
`m V = Hom_K(G, V)`. -/
theorem stemMulIndLie_stemClassOver {V : ComplexRep K.toSubgroup}
    (hV : V ∈ continuous K.toSubgroup) (f : SphereSelfMap K.toSubgroup V) :
    stemMulIndLie K (stemClassOver hV f) =
      stemClassOver (finiteIndex_mem_continuous K.isClosed_toSubgroup hV)
        (finiteIndexSphereMap f) :=
  burnsideStemEquivLie_eq_iff.2 (stemToBurnside_finiteIndexSphereMap K hV _ f)

/-- **The isomorphisms `I_G` and the multiplicative induction** (T. tom Dieck, *Transformation
Groups*, IV.(2.17), p. 245): `I_G(m(x)) = m̃(I_K(x))` for `x ∈ A(K)`, where `m : A(K) → A(G)` is
`[X] ↦ [Hom_K(G, X)]`. -/
theorem stemMulIndLie_burnsideStemEquivLie (x : LieBurnsideRing K.toSubgroup) :
    stemMulIndLie K (burnsideStemEquivLie K.toSubgroup x) =
      burnsideStemEquivLie G (mulInd K x) := by
  rw [stemMulIndLie_apply, stemToBurnside_burnsideStemEquivLie]

/-- **The degrees of `m̃ z`**: `d_H(m̃ z) = ∏ d_{K(i)}(z)`, the product over the `K`-orbits `K/K(i)`
of `G/H`, for a closed subgroup `H` of `G`. -/
theorem stemDegreeOver_stemMulIndLie (H : SubgroupSpace G)
    (z : StableStemOver (continuous K.toSubgroup)) :
    stemDegreeOver (continuous G) H.toSubgroup (stemMulIndLie K z) =
      ∏ᶠ ω : CosetOrbits K.toSubgroup H.toSubgroup,
        stemDegreeOver (continuous K.toSubgroup) (stabilizer K.toSubgroup ω.out) z := by
  rw [stemMulIndLie_apply, stemDegreeOver_burnsideStemEquivLie, mark_mulInd]
  rfl

end MulInd

/-! ### Finite groups -/

section Finite

variable [Finite G] [DiscreteTopology G]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] hG in
/-- For finite groups with the discrete topology the restriction of `ω₀ᴳ` along a homomorphism
`α : K → G` is `TopComb.stemPullback`. -/
theorem stemPullback_discreteRingEquiv {K : Type} [Group K] [Finite K] [TopologicalSpace K]
    [DiscreteTopology K] (α : K →* G) (z : StableStemOver (continuous G)) :
    stemPullback α (discreteRingEquiv z) =
      discreteRingEquiv (resRingHomContinuous α continuous_of_discreteTopology z) :=
  stableStem_ext fun L ↦ by
    rw [stemDegree_stemPullback, stemDegree_discreteRingEquiv, stemDegree_discreteRingEquiv,
      stemDegreeOver_resRingHomContinuous]

/-- For a finite group with the discrete topology the homomorphism `Φ : ω₀ᴳ → ω₀^{WH}` is
`TopComb.stemFixedPoints`. -/
theorem stemFixedPoints_discreteRingEquiv (H : SubgroupSpace G)
    [DiscreteTopology (NormalizerQuotient H.toSubgroup)] (z : StableStemOver (continuous G)) :
    stemFixedPoints H.toSubgroup (discreteRingEquiv z) =
      discreteRingEquiv (stemFixedPointsLie H z) :=
  stableStem_ext fun L ↦ by
    rw [stemDegree_stemFixedPoints, stemDegree_discreteRingEquiv, stemDegree_discreteRingEquiv]
    exact (stemDegreeOver_stemFixedPointsLie H (.mk L (isClosed_discrete _)) z).symm

/-- For a finite group with the discrete topology the multiplicative induction `m̃ : ω₀ᴷ → ω₀ᴳ` is
`TopComb.stemMulInd`. -/
theorem stemMulInd_discreteRingEquiv (K : SubgroupSpace G)
    (z : StableStemOver (continuous K.toSubgroup)) :
    stemMulInd K.toSubgroup (discreteRingEquiv z) = discreteRingEquiv (stemMulIndLie K z) :=
  stableStem_ext fun H ↦ by
    rw [stemDegree_stemMulInd, stemDegree_discreteRingEquiv]
    exact (stemDegreeOver_stemMulIndLie K (.mk H (isClosed_discrete _)) z).symm

end Finite

end TopComb
