module

public import TopComb.EquivariantHomotopy.StableTransfersLie.RestrictedStems
public import TopComb.EquivariantHomotopy.StableTheoryLie.InducedSpaces
public import TopComb.EquivariantHomotopy.WirthmullerLie.InducedMaps

/-!
# Stable maps on induced spaces, for models of the induced space

Let `H` be a closed subgroup of a compact Lie group `G`, let `X` be a pointed `H`-space and `Z` a
pointed `G`-space with a pointed `H`-map `η : X → Z`. If the `G`-map `G₊ ∧_H X → Z`,
`[g, x] ↦ g η(x)`, is an isomorphism, then by T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, II.(6.9), a stable `G`-map from `Z` to a pointed `G`-space `Y` is the same as a stable `H`-map
from `X` to `Y`.

* `TopComb.PointedEquivariantMap.IsInduced η`: the condition on `η`.
* `TopComb.StableClassesOver.restrictAlong η`: the homomorphism `ω₀ᴳ(Z; Y) → ω₀ᴴ(X; Y)`,
  `z ↦ res(z) ∘ η`; it is bijective if `η` is induced
  (`TopComb.StableClassesOver.bijective_restrictAlong`).
* `TopComb.StableClassesOver.extendAlong hη`: the inverse homomorphism.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti

universe v

namespace TopComb

open AdmissibleReps

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  {X Z : Type*} [TopologicalSpace X] [MulAction H X] {x₀ : X} [TopologicalSpace Z] [MulAction G Z]
  [ContinuousSMul G Z] {z₀ : Z}

/-- **Models of the induced space**: a pointed `H`-map `η : X → Z` with values in a pointed
`G`-space `Z` is induced if the `G`-map `G₊ ∧_H X → Z`, `[g, x] ↦ g η(x)`, has an inverse. -/
def PointedEquivariantMap.IsInduced (hz₀ : ∀ g : G, g • z₀ = z₀)
    (η : PointedEquivariantMap H X Z x₀ z₀) : Prop :=
  ∃ r : PointedEquivariantMap G Z (PointedInduced (H := H) x₀) z₀ PointedInduced.base,
    r.comp (PointedInduced.extend hz₀ η) = .id G PointedInduced.base ∧
      (PointedInduced.extend hz₀ η).comp r = .id G z₀

/-- The map `X → G₊ ∧_H X`, `x ↦ [e, x]`, is induced. -/
theorem InducedSpace.isInduced_unit [LocallyCompactSpace G] [ContinuousConstSMul H X] :
    (InducedSpace.unit (G := G) (H := H) x₀).IsInduced (PointedInduced.smul_base (H := H)) := by
  have h : PointedInduced.extend PointedInduced.smul_base (InducedSpace.unit (G := G) (H := H) x₀) =
      .id G PointedInduced.base := by
    refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
    obtain ⟨⟨g, x⟩, rfl⟩ := PointedInduced.exists_mk_eq z
    refine (PointedInduced.extend_apply _ _ g x).trans ((PointedInduced.smul_mk g 1 x).trans ?_)
    rw [mul_one]
    rfl
  exact ⟨.id G PointedInduced.base, h, h⟩

namespace StableClassesOver

variable {hx₀ : ∀ h : H, h • x₀ = x₀} {hz₀ : ∀ g : G, g • z₀ = z₀} {Y Y' : Type*}
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀}
  [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'} {hy₀' : ∀ g : G, g • y₀' = y₀'}

/-- **The homomorphism `ω₀ᴳ(Z; Y) → ω₀ᴴ(X; Y)`**, `z ↦ res(z) ∘ η`, of a pointed `H`-map
`η : X → Z`. -/
def restrictAlong (hx₀ : ∀ h : H, h • x₀ = x₀) (hz₀ : ∀ g : G, g • z₀ = z₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀) (η : PointedEquivariantMap H X Z x₀ z₀) :
    StableClassesOver (continuous G) hz₀ hy₀ →+
      StableClassesOver (continuous H) hx₀ (resFix H hy₀) :=
  ((compHom (𝒜 := continuous H) (hx₀ := hx₀) (hy₀ := resFix H hz₀) (hz₀ := resFix H hy₀)).flip
    (ofMap (continuous H) hx₀ (resFix H hz₀) η)).comp (resHomSubgroup H)

omit [IsTopologicalGroup G] [ContinuousSMul G Z] in
theorem restrictAlong_apply (η : PointedEquivariantMap H X Z x₀ z₀)
    (z : StableClassesOver (continuous G) hz₀ hy₀) :
    restrictAlong hx₀ hz₀ hy₀ η z =
      (resHomSubgroup H z : StableClassesOver (continuous H) (resFix H hz₀) (resFix H hy₀)) ⊚ₛ
        ofMap (continuous H) hx₀ (resFix H hz₀) η := rfl

omit [IsTopologicalGroup G] [ContinuousSMul G Z] in
/-- The homomorphism is compatible with the composition with stable `G`-maps `Y → Y'`. -/
theorem restrictAlong_comp (η : PointedEquivariantMap H X Z x₀ z₀)
    (w : StableClassesOver (continuous G) hy₀ hy₀')
    (z : StableClassesOver (continuous G) hz₀ hy₀) :
    restrictAlong hx₀ hz₀ hy₀' η (w ⊚ₛ z) =
      (resHomSubgroup H w : StableClassesOver (continuous H) (resFix H hy₀) (resFix H hy₀')) ⊚ₛ
        restrictAlong hx₀ hz₀ hy₀ η z := by
  rw [restrictAlong_apply, restrictAlong_apply, ← comp_assoc]
  exact congrArg (fun a ↦ a ⊚ₛ ofMap (continuous H) hx₀ (resFix H hz₀) η)
    (resHom_comp H.subtype _ _ _ _ w z)

variable [CompactSpace G] [T2Space G] [ContinuousConstSMul H X] [ContinuousSMul G Y]

/-- The homomorphism of `η` is the composition with `G₊ ∧_H X → Z`, `[g, x] ↦ g η(x)`, followed by
the isomorphism `ω₀ᴳ(G₊ ∧_H X; Y) ≅ ω₀ᴴ(X; Y)`. -/
theorem inducedEquivOfIsClosed_comp_extend (hH : IsClosed (H : Set G))
    (η : PointedEquivariantMap H X Z x₀ z₀) (z : StableClassesOver (continuous G) hz₀ hy₀) :
    (inducedEquivOfIsClosed hH (z ⊚ₛ ofMap (continuous G)
      (PointedInduced.smul_base (H := H) (x₀ := x₀)) hz₀ (PointedInduced.extend hz₀ η)) :
        StableClassesOver (continuous H) hx₀ (resFix H hy₀)) = restrictAlong hx₀ hz₀ hy₀ η z := by
  let E := ofMap (continuous G) (PointedInduced.smul_base (H := H) (x₀ := x₀)) hz₀
    (PointedInduced.extend hz₀ η)
  let u := ofMap (continuous H) hx₀ (resFix H (PointedInduced.smul_base (H := H) (x₀ := x₀)))
    (InducedSpace.unit x₀)
  have h1 : (resHomSubgroup H (z ⊚ₛ E) : StableClassesOver (continuous H)
      (resFix H PointedInduced.smul_base) (resFix H hy₀)) =
        (resHomSubgroup H z : StableClassesOver (continuous H) (resFix H hz₀) (resFix H hy₀)) ⊚ₛ
          resHomSubgroup H E := resHom_comp H.subtype _ _ _ _ z E
  have h2 : (resHomSubgroup H E : StableClassesOver (continuous H)
      (resFix H PointedInduced.smul_base) (resFix H hz₀)) =
        ofMap (continuous H) _ _ ((PointedInduced.extend hz₀ η).res H) :=
    resHom_ofMap H.subtype _ _ _ _
  have h3 : ((PointedInduced.extend hz₀ η).res H).comp (InducedSpace.unit x₀) = η :=
    Subtype.ext (EquivariantMap.ext fun x ↦
      (PointedInduced.extend_apply hz₀ η 1 x).trans (one_smul G _))
  refine (inducedEquivOfIsClosed_apply hH (z ⊚ₛ E)).trans ((mapHom_id_right _ _).trans ?_)
  rw [h1, h2, comp_assoc, ← ofMap_comp, h3, restrictAlong_apply]

/-- **T. tom Dieck, *Transformation Groups*, II.(6.9)**, for models of the induced space: for a
closed subgroup `H` of a compact group `G` and an induced map `η : X → Z` the homomorphism
`ω₀ᴳ(Z; Y) → ω₀ᴴ(X; Y)`, `z ↦ res(z) ∘ η`, is bijective. -/
theorem bijective_restrictAlong (hH : IsClosed (H : Set G)) {η : PointedEquivariantMap H X Z x₀ z₀}
    (hη : η.IsInduced hz₀) : Function.Bijective (restrictAlong hx₀ hz₀ hy₀ η) := by
  obtain ⟨r, h1, h2⟩ := hη
  let E := ofMap (continuous G) (PointedInduced.smul_base (H := H) (x₀ := x₀)) hz₀
    (PointedInduced.extend hz₀ η)
  let R := ofMap (continuous G) hz₀ (PointedInduced.smul_base (H := H) (x₀ := x₀)) r
  have hER : E ⊚ₛ R = one (continuous G) hz₀ := (ofMap_comp _ _).symm.trans (congrArg _ h2)
  have hRE : R ⊚ₛ E = one (continuous G) PointedInduced.smul_base :=
    (ofMap_comp _ _).symm.trans (congrArg _ h1)
  have hb : Function.Bijective fun z : StableClassesOver (continuous G) hz₀ hy₀ ↦ z ⊚ₛ E :=
    Function.bijective_iff_has_inverse.2 ⟨fun z ↦ z ⊚ₛ R,
      fun z ↦ (comp_assoc _ _ _).trans ((congrArg (z ⊚ₛ ·) hER).trans (comp_one z)),
      fun z ↦ (comp_assoc _ _ _).trans ((congrArg (z ⊚ₛ ·) hRE).trans (comp_one z))⟩
  have hc := (inducedEquivOfIsClosed (hx₀ := hx₀) (hy₀ := hy₀) hH).bijective.comp hb
  have hd : ⇑(restrictAlong hx₀ hz₀ hy₀ η) =
      ⇑(inducedEquivOfIsClosed (hx₀ := hx₀) (hy₀ := hy₀) hH) ∘ fun z ↦ z ⊚ₛ E :=
    funext fun z ↦ (inducedEquivOfIsClosed_comp_extend hH η z).symm
  rwa [hd]

/-- **The inverse homomorphism** `ω₀ᴴ(X; Y) → ω₀ᴳ(Z; Y)` for an induced map `η : X → Z`. -/
def extendAlong (hH : IsClosed (H : Set G)) {η : PointedEquivariantMap H X Z x₀ z₀}
    (hη : η.IsInduced hz₀) :
    StableClassesOver (continuous H) hx₀ (resFix H hy₀) ≃+
      StableClassesOver (continuous G) hz₀ hy₀ :=
  (AddEquiv.ofBijective _ (bijective_restrictAlong (hx₀ := hx₀) (hy₀ := hy₀) hH hη)).symm

theorem restrictAlong_extendAlong (hH : IsClosed (H : Set G))
    {η : PointedEquivariantMap H X Z x₀ z₀} (hη : η.IsInduced hz₀)
    (w : StableClassesOver (continuous H) hx₀ (resFix H hy₀)) :
    restrictAlong hx₀ hz₀ hy₀ η (extendAlong hH hη w) = w :=
  (AddEquiv.ofBijective _
    (bijective_restrictAlong (hx₀ := hx₀) (hy₀ := hy₀) hH hη)).apply_symm_apply w

/-- Two stable `G`-maps on `Z` agree if the composites of their restrictions with an induced map
`η : X → Z` agree. -/
theorem eq_of_restrictAlong_eq (hH : IsClosed (H : Set G))
    {η : PointedEquivariantMap H X Z x₀ z₀} (hη : η.IsInduced hz₀)
    {z z' : StableClassesOver (continuous G) hz₀ hy₀}
    (h : restrictAlong hx₀ hz₀ hy₀ η z = restrictAlong hx₀ hz₀ hy₀ η z') : z = z' :=
  (bijective_restrictAlong hH hη).1 h

end StableClassesOver

end TopComb
