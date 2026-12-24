module

public import TopComb.EquivariantHomotopy.StableTransfersLie.OrbitElement

/-!
# The transfer of an orbit as a stable map

Let `H` be a closed subgroup of a compact Lie group `G` and let `X` be a pointed `G`-space. The
transfer of the orbit `G/H` is a stable `G`-map from `X` to `G₊ ∧_H X`, which is `(G/H)⁺ ∧ X`. It is
the image of the inclusion `X → S^L ∧ X` of the origin of the tangent representation `L` under the
Wirthmüller isomorphism `ω₀ᴴ(X; S^L ∧ X) ≅ ω₀ᴳ(X; G₊ ∧_H X)` (T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, II.(6.14), and II.8 for `X = S⁰`).

* `TopComb.OrbitTangentData H`: a smooth structure of `G` and a normed `H`-module `L` which is
  isomorphic to the tangent representation of `G/H`.
* `TopComb.StableClassesOver.transferElement H`: the transfer, an element of `ω₀ᴳ(X; G₊ ∧_H X)`.
* `TopComb.StableClassesOver.ofMap_comp_transferElement`: it is natural in the pointed `G`-space
  `X`.
* `TopComb.StableClassesOver.act_comp_transferElement`: the composite with the action map
  `G₊ ∧_H X → X`, `[g, x] ↦ g x`, is the multiplication by the element `[G/H]` of `A(G)`.
-/

@[expose] public section

noncomputable section

open Set Topology Module Manifold TauCeti

open scoped ContDiff

namespace TopComb

open AdmissibleReps StableClassesOver LieBurnsideRing

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

/-- **Data for the transfer of an orbit** `G/H`: a smooth structure of the compact Lie group `G`,
and an `H`-module `L` with an invariant norm and an equivariant isomorphism of `L` with the tangent
space of `G/H` at the coset of `1`. -/
structure OrbitTangentData (H : SubgroupSpace G) where
  /-- The dimension of `G`. -/
  dim : ℕ
  /-- The charts of `G`. -/
  chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin dim)) G
  lieGroup : LieGroup (𝓡 dim) ∞ G
  /-- The tangent representation. -/
  L : Type
  /-- The norm of `L`. -/
  normedAddCommGroup : NormedAddCommGroup L
  /-- The real vector space `L`. -/
  normedSpace : NormedSpace ℝ L
  finiteDimensional : FiniteDimensional ℝ L
  /-- The action of `H` on `L`. -/
  distribMulAction : DistribMulAction H.toSubgroup L
  smulCommClass : SMulCommClass H.toSubgroup ℝ L
  /-- The isomorphism of `L` with the tangent space of `G/H`. -/
  θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace (𝓡 dim) H.toSubgroup
  norm_smul : ∀ (h : H.toSubgroup) (l : L), ‖h • l‖ = ‖l‖
  map_smul : letI := cosetIsotropyAction (𝓡 dim) H.isClosed_toSubgroup
    ∀ (h : H.toSubgroup) l, θ (h • l) = h • θ l

namespace OrbitTangentData

attribute [instance] chartedSpace lieGroup normedAddCommGroup normedSpace finiteDimensional
  distribMulAction smulCommClass

variable [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- A compact Lie group has a smooth structure, and there is an invariant norm on the tangent space
of `G/H`. -/
instance instNonempty (H : SubgroupSpace G) : Nonempty (OrbitTangentData H) := by
  obtain ⟨_, d, cs, hd⟩ := hG.out
  have hd' : LieGroup (𝓡 d) ∞ G := hd
  obtain ⟨L, i₁, i₂, i₃, i₄, i₅, θ, hL, hθ⟩ :=
    exists_tangent_representation (𝓡 d) H.isClosed_toSubgroup
  exact ⟨⟨d, cs, hd', L, i₁, i₂, i₃, i₄, i₅, θ, hL, hθ⟩⟩

/-- Some data for the transfer of the orbit `G/H`. -/
def some (H : SubgroupSpace G) : OrbitTangentData H := Classical.choice inferInstance

end OrbitTangentData

/-- The map `G₊ ∧_H X → G₊ ∧_H X` of the identity of `X` is the identity. -/
theorem InducedSpace.inducedMap_id {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G} {X : Type*} [TopologicalSpace X]
    [MulAction H X] [ContinuousConstSMul H X] {x₀ : X} :
    InducedSpace.inducedMap (G := G) (.id H x₀) = .id G PointedInduced.base := by
  refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
  obtain ⟨⟨g, x⟩, rfl⟩ := PointedInduced.exists_mk_eq z
  exact InducedSpace.inducedMap_mk (.id H x₀) g x

namespace StableClassesOver

variable [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] (H : SubgroupSpace G)
  {X X' : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  {x₀' : X'} (hx₀' : ∀ g : G, g • x₀' = x₀')

/-- **The transfer of the orbit `G/H` as a stable map** `X → G₊ ∧_H X`, for a closed subgroup `H`
of a compact Lie group `G` and a pointed `G`-space `X`: the image of the inclusion of the origin
`X → S^L ∧ X` under the Wirthmüller isomorphism, for some choice of the data
`TopComb.OrbitTangentData H`. -/
def transferElement : StableClassesOver (continuous G) hx₀
    (PointedInduced.smul_base (H := H.toSubgroup) (x₀ := x₀)) :=
  have := isCompact_iff_compactSpace.1 H.isClosed_toSubgroup.isCompact
  wirthmullerCompactLie (hx₀ := hx₀) (OrbitTangentData.some H).norm_smul
    (OrbitTangentData.some H).map_smul (ofMap (continuous H.toSubgroup) (resFix H.toSubgroup hx₀)
      (suspBase (OrbitTangentData.some H).L (resFix H.toSubgroup hx₀))
        (originMap (OrbitTangentData.some H).L (resFix H.toSubgroup hx₀)))

/-- **The transfer is natural**: for a pointed `G`-map `f : X → X'` the composite of the transfer
of `X` with `[g, x] ↦ [g, f(x)]` is the composite of `f` with the transfer of `X'`. -/
theorem ofMap_comp_transferElement (f : PointedEquivariantMap G X X' x₀ x₀') :
    ofMap (continuous G) PointedInduced.smul_base PointedInduced.smul_base
        (InducedSpace.inducedMap (f.res H.toSubgroup)) ⊚ₛ transferElement H hx₀ =
      transferElement H hx₀' ⊚ₛ ofMap (continuous G) hx₀ hx₀' f := by
  have := isCompact_iff_compactSpace.1 H.isClosed_toSubgroup.isCompact
  let D := OrbitTangentData.some H
  let K := H.toSubgroup
  have h1 : (mapHom ((.id G x₀ : PointedEquivariantMap G X X x₀ x₀).res K)
      (repSmashMap (resFix K hx₀) (resFix K hx₀') D.L (f.res K))
        (ofMap (continuous K) (resFix K hx₀) (suspBase D.L (resFix K hx₀))
          (originMap D.L (resFix K hx₀))) :
      StableClassesOver (continuous K) (resFix K hx₀) (suspBase D.L (resFix K hx₀'))) =
      mapHom (f.res K) (repSmashMap (resFix K hx₀') (resFix K hx₀') D.L (.id K x₀'))
        (ofMap (continuous K) (resFix K hx₀') (suspBase D.L (resFix K hx₀'))
          (originMap D.L (resFix K hx₀'))) := by
    rw [mapHom_eq_comp, mapHom_eq_comp, ← ofMap_comp, ← ofMap_comp, ← ofMap_comp, ← ofMap_comp]
    exact congrArg _ (Subtype.ext (EquivariantMap.ext fun _ ↦ rfl))
  have h2 := congrArg (wirthmullerCompactLie (hx₀ := hx₀) D.norm_smul D.map_smul) h1
  have h3 := wirthmullerCompactLie_mapHom (hx₀ := hx₀) (hx₀' := hx₀)
    (hy₀' := resFix K hx₀') D.norm_smul D.map_smul
    (.id G x₀) (f.res K) (ofMap (continuous K) (resFix K hx₀) (suspBase D.L (resFix K hx₀))
      (originMap D.L (resFix K hx₀)))
  have h4 := wirthmullerCompactLie_mapHom (hx₀ := hx₀') (hx₀' := hx₀)
    (hy₀' := resFix K hx₀') D.norm_smul D.map_smul
    f (.id K x₀') (ofMap (continuous K) (resFix K hx₀') (suspBase D.L (resFix K hx₀'))
      (originMap D.L (resFix K hx₀')))
  rw [InducedSpace.inducedMap_id] at h4
  exact (mapHom_id_left _ _).symm.trans ((h3.symm.trans (h2.trans h4)).trans
    (mapHom_id_right _ _))

/-- **The composite of the transfer with the action map is the multiplication by `[G/H]`**: for a
closed subgroup `H` of a compact Lie group `G` and a pointed `G`-space `X` the composite
`X → G₊ ∧_H X → X` of the transfer with `[g, x] ↦ g x` is the image of `[G/H] ∈ A(G)` in
`ω₀ᴳ(X; X)`. -/
theorem act_comp_transferElement :
    ofMap (continuous G) PointedInduced.smul_base hx₀ (PointedInduced.act H.toSubgroup hx₀) ⊚ₛ
      transferElement H hx₀ = burnsideClassHom hx₀ (orbit H) := by
  have := isCompact_iff_compactSpace.1 H.isClosed_toSubgroup.isCompact
  let D := OrbitTangentData.some H
  refine Eq.trans ?_ (orbitTransferLie_one (H := H) D.norm_smul D.map_smul hx₀)
  refine (mapHom_id_left _ _).symm.trans (Eq.trans ?_
    (orbitTransferLie_apply D.norm_smul D.map_smul _).symm)
  refine congrArg (fun z ↦ mapHom (.id G x₀) (PointedInduced.act H.toSubgroup hx₀)
    (wirthmullerCompactLie (hx₀ := hx₀) D.norm_smul D.map_smul z)) ?_
  rw [mapHom_id_left, one, ← ofMap_comp]
  rfl

end StableClassesOver

end TopComb
