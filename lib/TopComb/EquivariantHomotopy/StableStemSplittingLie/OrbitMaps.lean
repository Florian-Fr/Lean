module

public import TopComb.EquivariantHomotopy.StableStemSplittingLie.CellComponents
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.PointBasis
public import TopComb.EquivariantHomotopy.StableTransfersLie.InducedAlong

/-!
# Stable maps between orbits of a compact Lie group

Let `G` be a compact Lie group, `H` a closed subgroup and `Y` a pointed `G`-space.

* `TopComb.orbitSourceEquivLie`: the isomorphism `ω₀ᴳ((G/H)⁺; Y) ≅ ω₀ᴴ(Y)`, which is the restriction
  to `H` followed by the map induced by the `H`-map `S⁰ → (G/H)⁺` with the value `eH`.
* `TopComb.orbitMapBasisLie`: a basis of the group `ω₀ᴳ((G/H)⁺; X⁺)` of stable maps `G/H → X` for a
  Hausdorff `G`-space `X` such that the path components of the fixed point sets are open. It is
  indexed by the classes of the pairs `(L, x)`, where `L` is a closed subgroup of `H` with finite
  `N_H L/L` and `x ∈ X^L`; the element of `(L, x)` corresponds to `x(f) ∈ ω₀ᴴ(X⁺)` for the `H`-map
  `f : H/L → X`, `hL ↦ h x`.
* `TopComb.hasOpenFixedComponents_quotient`: the condition on `X` holds for `X = G/K`, where `K`
  is a closed subgroup.

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(8.13), Exercise 8, p. 160.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Module

universe v

namespace TopComb

open AdmissibleReps StableClassesOver

/-! ### The `H`-map `S⁰ → (G/H)⁺` -/

section Source

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)

/-- The pointed `H`-map `S⁰ → (G/H)⁺` with the value `eH`. -/
def unitCosetMap : PointedEquivariantMap H ZeroSphere.{0} (AddBasepoint (G ⧸ H)) (Sum.inr ())
    (Sum.inr ()) :=
  ZeroSphere.toPoint (resFix H (AddBasepoint.smul_base (G := G) (Z := G ⧸ H)))
    (Sum.inl ((1 : G) : G ⧸ H)) fun h ↦ congrArg Sum.inl (unitCoset_mem_fixedSet H h h.2)

/-- The space `(G/H)⁺` is induced from the `H`-space `S⁰`: the `G`-map `G₊ ∧_H S⁰ → (G/H)⁺`,
`[g, 1] ↦ gH`, is an isomorphism. -/
theorem isInduced_unitCosetMap [LocallyCompactSpace G] :
    (unitCosetMap H).IsInduced (AddBasepoint.smul_base (G := G) (Z := G ⧸ H)) := by
  have : ContinuousSMul G (PointedInduced (H := H) (Sum.inr () : ZeroSphere.{0})) :=
    PointedInduced.continuousSMul
  have hx : (PointedInduced.mk 1 (Sum.inl PUnit.unit) :
      PointedInduced (H := H) (Sum.inr () : ZeroSphere.{0})) ∈ fixedSet H _ := fun h hh ↦
    (PointedInduced.mk_one_smul (⟨h, hh⟩ : H) (Sum.inl PUnit.unit : ZeroSphere.{0})).symm
  let ρ := OrbitComponent.pointMap H hx
  have hρ (g : G) : ρ (g : G ⧸ H) = PointedInduced.mk g (Sum.inl PUnit.unit) := by
    refine (OrbitComponent.pointMap_mk H hx g).trans ((PointedInduced.smul_mk g 1 _).trans ?_)
    rw [mul_one]
  let r : PointedEquivariantMap G (AddBasepoint (G ⧸ H))
      (PointedInduced (H := H) (Sum.inr () : ZeroSphere.{0})) (Sum.inr ()) PointedInduced.base :=
    ⟨⟨⟨Sum.elim ρ fun _ ↦ PointedInduced.base,
      continuous_sum_dom.2 ⟨ρ.continuous, continuous_const⟩⟩, by
        rintro g (q | t)
        · exact ρ.map_smul g q
        · exact (PointedInduced.smul_base g).symm⟩, rfl⟩
  have hη (g : G) : (PointedInduced.extend (AddBasepoint.smul_base (G := G) (Z := G ⧸ H))
      (unitCosetMap H)).1 (PointedInduced.mk g (Sum.inl PUnit.unit)) = Sum.inl (g : G ⧸ H) := by
    refine (PointedInduced.extend_apply _ _ g _).trans (congrArg Sum.inl ?_)
    change ((g * 1 : G) : G ⧸ H) = g
    rw [mul_one]
  refine ⟨r, (PointedInduced.equiv PointedInduced.smul_base).injective
    (Subtype.ext (EquivariantMap.ext fun t ↦ ?_)), Subtype.ext (EquivariantMap.ext fun t ↦ ?_)⟩
  · rcases t with t | t
    · exact (congrArg r.1 (hη 1)).trans (hρ 1)
    · exact (PointedInduced.restrict (r.comp (PointedInduced.extend _ (unitCosetMap H)))).2.trans
        (PointedInduced.restrict (.id G PointedInduced.base)).2.symm
  · rcases t with q | t
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact (congrArg _ (hρ g)).trans (hη g)
    · exact (PointedInduced.extend (AddBasepoint.smul_base (G := G) (Z := G ⧸ H))
        (unitCosetMap H)).2

end Source

/-! ### The isomorphism -/

section Equiv

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {H : Subgroup G} (hH : IsClosed (H : Set G)) {Y : Type*} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)

/-- **The isomorphism** `ω₀ᴳ((G/H)⁺; Y) ≅ ω₀ᴴ(Y)` for a closed subgroup `H` of a compact Lie group
`G` and a pointed `G`-space `Y` (T. tom Dieck, *Transformation Groups*, II.(8.13), Exercise 8,
p. 160). -/
def orbitSourceEquivLie :
    StableClassesOver (continuous G) (AddBasepoint.smul_base (G := G) (Z := G ⧸ H)) hy₀ ≃+
      StableClassesOver (continuous H) (ZeroSphere.fix.{0} H) (resFix H hy₀) :=
  .ofBijective (restrictAlong (ZeroSphere.fix.{0} H) AddBasepoint.smul_base hy₀ (unitCosetMap H))
    (bijective_restrictAlong hH (isInduced_unitCosetMap H))

/-- The isomorphism `ω₀ᴳ((G/H)⁺; Y) ≅ ω₀ᴴ(Y)` is the restriction to `H` followed by the map induced
by the `H`-map `S⁰ → (G/H)⁺` with the value `eH`. -/
theorem orbitSourceEquivLie_apply (z : StableClassesOver (continuous G)
    (AddBasepoint.smul_base (G := G) (Z := G ⧸ H)) hy₀) :
    orbitSourceEquivLie hH hy₀ z = StableClassesOver.mapHom (unitCosetMap H) (.id H y₀)
      (resHomSubgroup H z : StableClassesOver (continuous H)
        (resFix H (AddBasepoint.smul_base (G := G) (Z := G ⧸ H))) (resFix H hy₀)) :=
  (mapHom_id_right _ _).symm

end Equiv

/-! ### The basis -/

section Basis

/-- The condition on the path components of the fixed point sets passes to subgroups. -/
theorem HasOpenFixedComponents.subgroup {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] (hX : HasOpenFixedComponents G X) (H : Subgroup G) :
    HasOpenFixedComponents H X := by
  have h1 (S S' : Set X) (hS : S = S') (h : ∀ y : S', IsOpen (pathComponent y)) (y : S) :
      IsOpen (pathComponent y) := by
    subst hS
    exact h y
  refine fun L ↦ h1 _ _ (Set.ext fun x ↦ ⟨?_, ?_⟩) (hX (L.map H.subtype))
  · rintro hx ⟨_, ⟨k, hk, rfl⟩⟩
    exact hx ⟨k, hk⟩
  · exact fun hx k ↦ hx ⟨_, ⟨k.1, k.2, rfl⟩⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

omit [T2Space G] in
/-- The path components of the fixed point sets `(G/K)^L` are open, for a closed subgroup `K` of a
compact Lie group `G`. -/
theorem hasOpenFixedComponents_quotient (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) : HasOpenFixedComponents G (G ⧸ K) :=
  fun L q ↦ isOpen_pathComponent_fixedPoints_quotient hG L hK q

variable {X : Type v} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {H : Subgroup G} (hH : IsClosed (H : Set G)) [CompactSpace H]
  [Fact (TopologicalGroup.IsFiniteDimRealLieGroup H)]

/-- **The basis of the group** `ω₀ᴳ((G/H)⁺; X⁺)` **of stable maps** `G/H → X`, for a closed subgroup
`H` of a compact Lie group `G` and a Hausdorff `G`-space `X` such that the path components of the
fixed point sets are open, for example `X = G/K` (T. tom Dieck, *Transformation Groups*, II.(8.13),
Exercise 8, p. 160). It is indexed by the isomorphism classes of the objects `f : H/L → X` of
`π₀(H, X)` with finite `N_H L/L`. -/
def orbitMapBasisLie (hX : HasOpenFixedComponents H X) :
    Basis {c : ComponentClass H X // c.orbitType.HasFiniteWeylGroup} ℤ
      (StableClassesOver (continuous G) (AddBasepoint.smul_base (G := G) (Z := G ⧸ H))
        (AddBasepoint.smul_base (G := G) (Z := X))) :=
  (lieComponentBasis hX).map (orbitSourceEquivLie hH
    (AddBasepoint.smul_base (G := G) (Z := X))).symm.toIntLinearEquiv

/-- The defining property of the members of the basis: the member of the class of `f : H/L → X`
corresponds to `x(f) ∈ ω₀ᴴ(X⁺)`. -/
theorem orbitSourceEquivLie_orbitMapBasisLie (hX : HasOpenFixedComponents H X)
    (c : {c : ComponentClass H X // c.orbitType.HasFiniteWeylGroup}) :
    orbitSourceEquivLie hH (AddBasepoint.smul_base (G := G) (Z := X)) (orbitMapBasisLie hH hX c) =
      c.1.lieTransferElement := by
  rw [← lieComponentBasis_apply hX, orbitMapBasisLie, Basis.map_apply]
  exact AddEquiv.apply_symm_apply _ _

end Basis

end TopComb
