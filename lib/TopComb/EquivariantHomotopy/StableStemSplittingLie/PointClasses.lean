module

public import TopComb.AdditiveInvariant.Over.Component
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.InfiniteWeylVanishing
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.TransferVanishing
public import TopComb.EquivariantHomotopy.StableTransfersLie.TransferElement

/-!
# The elements `x(f)` of `ω₀ᴳ(X⁺)` for a compact Lie group

Let `G` be a compact Lie group, `X` a `G`-space, `H` a closed subgroup and `f : G/H → X` a `G`-map
with the value `x = f(eH) ∈ X^H`. The transfer of the orbit `G/H` gives an element
`x(f) = f_* tr_H(1)` of `ω₀ᴳ(X⁺)` (`TopComb.LiePlusClasses.pointClass`).

* `TopComb.StableClassesOver.orbitPointClass_eq_pointClass`: it can be computed with each smooth
  structure of `G` and each form of the tangent representation of `G/H`.
* `TopComb.LiePlusClasses.pointClass_eq_liePlusHom`: it is the image of `tr_H(1) ∈ ω₀ᴳ((G/H)⁺)`.
* `TopComb.LiePlusClasses.pointClass_eq_of_ofPoint_eq`: it depends only on the isomorphism class of
  `f` in the component category `π₀(G, X)`; the element of a class is
  `TopComb.ComponentClass.lieTransferElement`.
* `TopComb.LiePlusClasses.pointClass_eq_zero`: it is zero if `NH/H` is infinite.

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(8.13), Exercise 7, p. 160.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti

open scoped ContDiff Manifold

universe v w

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {Y : Type w} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
/-- The coset of `1` is fixed by `H`. -/
theorem unitCoset_mem_fixedSet (H : Subgroup G) : ((1 : G) : G ⧸ H) ∈ fixedSet H (G ⧸ H) :=
  OrbitComponent.map_one_mem_fixedSet (EquivariantMap.id G (G ⧸ H))

namespace LiePlusClasses

section Element

variable [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The element** `x(f) = f_* tr_H(1) ∈ ω₀ᴳ(X⁺)` of the `G`-map `f : G/H → X`, `gH ↦ g x`, for a
closed subgroup `H` of a compact Lie group `G` and a point `x ∈ X^H`: the image of the class of the
`H`-map `S⁰ → X⁺` with the value `x` under the transfer of the orbit `G/H` (T. tom Dieck,
*Transformation Groups*, II.(8.13), Exercise 7, p. 160). -/
def pointClass (H : Subgroup G) (hH : IsClosed (H : Set G)) (x : X) (hx : x ∈ fixedSet H X) :
    LiePlusClasses G X :=
  let K := SubgroupSpace.mk H hH
  let D := OrbitTangentData.some K
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hH.isCompact
  StableClassesOver.orbitPointClass.{0} (H := K.toSubgroup) (hH := K.isClosed_toSubgroup)
    D.norm_smul D.map_smul AddBasepoint.smul_base (Sum.inl x) fun h ↦ congrArg Sum.inl (hx h h.2)

section Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  [ChartedSpace M G] [LieGroup I ∞ G] {H : Subgroup G} [CompactSpace H]
  {hH : IsClosed (H : Set G)} {L : Type*} [NormedAddCommGroup L]
  [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction H L] [SMulCommClass H ℝ L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H} (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
  (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l)

/-- The element `x(f)` can be computed with each smooth structure of `G` and each form of the
tangent representation of `G/H`. -/
theorem _root_.TopComb.StableClassesOver.orbitPointClass_eq_pointClass (x : X)
    (hx : ∀ h : H, h • (Sum.inl x : AddBasepoint X) = Sum.inl x) :
    StableClassesOver.orbitPointClass.{0} hL hθ AddBasepoint.smul_base (Sum.inl x) hx =
      pointClass H hH x fun h hh ↦ Sum.inl_injective (hx ⟨h, hh⟩) := by
  have h (y : AddBasepoint X) (hy : y = (1 : G) • Sum.inl x) (hy' : ∀ h : H, h • y = y) :
      StableClassesOver.orbitPointClass.{0} hL hθ AddBasepoint.smul_base y hy' =
        pointClass H hH x fun h hh ↦ Sum.inl_injective (hx ⟨h, hh⟩) := by
    subst hy
    have : CompactSpace (SubgroupSpace.mk H hH).toSubgroup := ‹CompactSpace H›
    exact StableClassesOver.orbitPointClass_conj
      (OrbitTangentData.some (SubgroupSpace.mk H hH)).norm_smul
      (OrbitTangentData.some (SubgroupSpace.mk H hH)).map_smul hL hθ AddBasepoint.smul_base 1
      (fun k ↦ by
        rw [inv_one, one_mul, mul_one]
        exact Iff.rfl) (Sum.inl x) (fun h ↦ hx h) hy'
  exact h _ (one_smul G _).symm hx

end Data

/-- The elements of a point `x ∈ X^H` and of the point `g x`, which is fixed by `g H g⁻¹`, are
equal. -/
theorem pointClass_smul {H K : Subgroup G} (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    {x : X} (hx : x ∈ fixedSet H X) (g : G) (hg : ∀ k, k ∈ K ↔ g⁻¹ * k * g ∈ H)
    (hx' : g • x ∈ fixedSet K X) : pointClass K hK (g • x) hx' = pointClass H hH x hx := by
  let DH := OrbitTangentData.some (SubgroupSpace.mk H hH)
  let DK := OrbitTangentData.some (SubgroupSpace.mk K hK)
  have : CompactSpace (SubgroupSpace.mk H hH).toSubgroup :=
    isCompact_iff_compactSpace.1 hH.isCompact
  have : CompactSpace (SubgroupSpace.mk K hK).toSubgroup :=
    isCompact_iff_compactSpace.1 hK.isCompact
  exact StableClassesOver.orbitPointClass_conj DH.norm_smul DH.map_smul DK.norm_smul DK.map_smul
    AddBasepoint.smul_base g hg (Sum.inl x) (fun h ↦ congrArg Sum.inl (hx h h.2)) fun h ↦
      congrArg Sum.inl (hx' h h.2)

/-- **Naturality**: a `G`-map `φ : X → Y` maps `x(f)` to `x(φ ∘ f)`. -/
theorem liePlusHom_pointClass (φ : EquivariantMap G X Y) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) {x : X} (hx : x ∈ fixedSet H X) :
    liePlusHom φ (pointClass H hH x hx) =
      pointClass H hH (φ x) fun h hh ↦ by rw [← φ.map_smul, hx h hh] := by
  let D := OrbitTangentData.some (SubgroupSpace.mk H hH)
  have : CompactSpace (SubgroupSpace.mk H hH).toSubgroup :=
    isCompact_iff_compactSpace.1 hH.isCompact
  exact StableClassesOver.mapHom_orbitPointClass D.norm_smul D.map_smul AddBasepoint.smul_base
    (Sum.inl x) (fun h ↦ congrArg Sum.inl (hx h h.2)) AddBasepoint.smul_base (AddBasepoint.map φ)
      fun h ↦ congrArg Sum.inl ((φ.map_smul _ _).symm.trans (congrArg φ (hx h h.2)))

/-- **The elements of points with infinite Weyl group are zero**: `x(f) = 0` for `f : G/H → X`, if
`NH/H` is infinite. -/
theorem pointClass_eq_zero {H : Subgroup G} (hH : IsClosed (H : Set G))
    [Infinite (NormalizerQuotient H)] {x : X} (hx : x ∈ fixedSet H X) :
    pointClass H hH x hx = 0 := by
  let D := OrbitTangentData.some (SubgroupSpace.mk H hH)
  have : CompactSpace (SubgroupSpace.mk H hH).toSubgroup :=
    isCompact_iff_compactSpace.1 hH.isCompact
  have : Infinite (NormalizerQuotient (SubgroupSpace.mk H hH).toSubgroup) :=
    ‹Infinite (NormalizerQuotient H)›
  exact StableClassesOver.orbitPointClass_eq_zero D.norm_smul D.map_smul _ _

/-- The element `x(f)` is the image of `tr_H(1) ∈ ω₀ᴳ((G/H)⁺)`, which is the element of the coset
`eH`, under `f : G/H → X`. -/
theorem pointClass_eq_liePlusHom {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) : pointClass H hH x hx =
      liePlusHom (OrbitComponent.pointMap H hx) (pointClass H hH ((1 : G) : G ⧸ H)
        (unitCoset_mem_fixedSet H)) := by
  refine Eq.trans ?_ (liePlusHom_pointClass _ hH _).symm
  congr 1
  exact (OrbitComponent.pointMap_one H hx).symm

/-- The element `x(f)` does not change along a path in `X^H`. -/
theorem pointClass_eq_of_joinedIn {H : Subgroup G} (hH : IsClosed (H : Set G)) {x x' : X}
    (h : JoinedIn (fixedSet H X) x x') :
    pointClass H hH x h.source_mem = pointClass H hH x' h.target_mem := by
  refine (pointClass_eq_liePlusHom hH h.source_mem).trans
    (Eq.trans ?_ (pointClass_eq_liePlusHom hH h.target_mem).symm)
  refine congrArg (fun φ : LiePlusClasses G (G ⧸ H) →+ LiePlusClasses G X ↦ φ _)
    (liePlusHom_congr ?_)
  refine (EquivariantHomotopyClasses.mk_eq_mk_iff).1
    ((OrbitComponent.mk_eq_mk_iff_joinedIn _ _).2 ?_)
  rwa [OrbitComponent.pointMap_one, OrbitComponent.pointMap_one]

/-- The element `x(f)` depends only on the isomorphism class of `f` in `π₀(G, X)`. -/
theorem pointClass_eq_of_ofPoint_eq {H K : Subgroup G} {hH : IsClosed (H : Set G)}
    {hK : IsClosed (K : Set G)} {x y : X} {hx : x ∈ fixedSet H X} {hy : y ∈ fixedSet K X}
    (h : ComponentClass.ofPoint H hH hx = ComponentClass.ofPoint K hK hy) :
    pointClass H hH x hx = pointClass K hK y hy := by
  obtain ⟨g, hg, hj⟩ := ComponentClass.ofPoint_eq_ofPoint_iff.1 h
  exact (pointClass_eq_of_joinedIn hH hj).trans (pointClass_smul hK hH hy g hg hj.target_mem)

end Element

end LiePlusClasses

/-! ### The element of a class of the component category -/

namespace ComponentClass

variable [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The element** `x(f) = f_* tr_H(1) ∈ ω₀ᴳ(X⁺)` of the isomorphism class of an object
`f : G/H → X` of `π₀(G, X)`, for a compact Lie group `G`. -/
def lieTransferElement (c : ComponentClass G X) : LiePlusClasses G X :=
  LiePlusClasses.pointClass c.exists_eq_ofPoint.choose
    c.exists_eq_ofPoint.choose_spec.choose
      c.exists_eq_ofPoint.choose_spec.choose_spec.choose
        c.exists_eq_ofPoint.choose_spec.choose_spec.choose_spec.choose

/-- The element of the class of a point `x ∈ X^H`. -/
theorem lieTransferElement_ofPoint {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) :
    (ofPoint H hH hx).lieTransferElement = LiePlusClasses.pointClass H hH x hx :=
  LiePlusClasses.pointClass_eq_of_ofPoint_eq
    (ofPoint H hH hx).exists_eq_ofPoint.choose_spec.choose_spec.choose_spec.choose_spec.symm

/-- The element of the class of a `G`-map `f : G/H → X` is `f_* tr_H(1)`, where
`tr_H(1) ∈ ω₀ᴳ((G/H)⁺)` is the element of the coset `eH`. -/
theorem lieTransferElement_mk {H : Subgroup G} (hH : IsClosed (H : Set G))
    (f : EquivariantMap G (G ⧸ H) X) :
    (mk (⟨H, hH, .mk f⟩ : OrbitComponent G X)).lieTransferElement =
      liePlusHom f (LiePlusClasses.pointClass H hH ((1 : G) : G ⧸ H)
        (unitCoset_mem_fixedSet H)) := by
  have hx := OrbitComponent.map_one_mem_fixedSet f
  have hf : OrbitComponent.pointMap H hx = f :=
    (fixedPointEquiv H).injective (Subtype.ext (OrbitComponent.pointMap_one H hx))
  have h1 : (mk (⟨H, hH, .mk f⟩ : OrbitComponent G X)) = ofPoint H hH hx := by
    rw [ofPoint, OrbitComponent.ofPoint, hf]
  rw [h1, lieTransferElement_ofPoint]
  exact (LiePlusClasses.pointClass_eq_liePlusHom hH hx).trans (by rw [hf])

/-- The element of a class of type `(H)` is zero, if `NH/H` is infinite. -/
theorem lieTransferElement_eq_zero {c : ComponentClass G X}
    (hc : ¬ c.orbitType.HasFiniteWeylGroup) : c.lieTransferElement = 0 := by
  obtain ⟨H, hH, x, hx, rfl⟩ := c.exists_eq_ofPoint
  have : Infinite (NormalizerQuotient H) := not_finite_iff_infinite.1 hc
  rw [lieTransferElement_ofPoint, LiePlusClasses.pointClass_eq_zero]

end ComponentClass

end TopComb
