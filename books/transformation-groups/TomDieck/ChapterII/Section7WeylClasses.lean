module

public import TopComb.EquivariantHomotopy.FamilyHomology.WeylSmash
public import TomDieck.ChapterII.Section7Join

/-!
# Chapter II, Section 7: (7.3) and (7.4) with the space `EW`

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section II.7, pp. 151–152. For open
`H`-adjacent families `𝔉₁ ⊇ 𝔉₂` the map (7.3) is
`b : [X, E𝔉₁/E𝔉₂ ∧ Y]⁰_G → [X^H, EW⁺ ∧ Y^H]⁰_W`, `W = NH/H`. In `Section7.lean` its target is stated
with `E𝔉₁^H`; here it is stated with Milnor's space `EW = W * W * ⋯`. The two are related by a
`W`-map `c : E𝔉₁^H → EW`; the map `b` does not depend on its choice.
-/

@[expose] public section

open Set TopComb

namespace TomDieck

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {Y : Type u} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y} {X : Type u} [TopologicalSpace X] [MulAction G X]
  {x₀ : X} {E : GTopPair G} [T2Space E.carrier] [T2Space Y] {H : Subgroup G}

/-- **Display II.(7.3)** (p. 151): the map `b : [X, E𝔉₁/E𝔉₂ ∧ Y]⁰_G → [X^H, EW⁺ ∧ Y^H]⁰_W`,
`W = NH/H`, given by restriction to the `H`-fixed points, the identification
`(E𝔉₁/E𝔉₂ ∧ Y)^H ≅ (E𝔉₁^H)⁺ ∧ Y^H`, and a `W`-map `c : E𝔉₁^H → EW`. -/
noncomputable def display_II_7_3_universal (hx₀ : ∀ g : G, g • x₀ = x₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀) (hE : IsClosed (E.sub : Set E.carrier))
    (hsub : ∀ x ∈ E.sub, x ∉ MulAction.fixedPoints H E.carrier)
    (c : EquivariantMap (NormalizerQuotient H) (MulAction.fixedPoints H E.carrier)
      (MilnorJoin (NormalizerQuotient H))) :
    PointedEquivariantHomotopyClasses G X (PairSmash E hy₀) x₀ Smash.base →
      PointedEquivariantHomotopyClasses (NormalizerQuotient H) (MulAction.fixedPoints H X)
        (PlusSmash (smul_fixedBasepoint H hy₀) (MilnorJoin (NormalizerQuotient H)))
          ⟨x₀, fun h => hx₀ h⟩ Smash.base :=
  weylSmashClass hy₀ hx₀ hE hsub c

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Display II.(7.3)** (p. 151), independence of the choice. For open `H`-adjacent families
`𝔉₁ ⊇ 𝔉₂` of a compact Lie group there is exactly one map `b` which is the map of (7.3) for every
`W`-map `c : E𝔉₁^H → EW`. -/
theorem display_II_7_3_existsUnique (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {F₁ F₂ : Set (Subgroup G)} (hF₁ : IsIsotropyFamily F₁) (hF₂ : IsOpenFamily F₂)
    (hF : IsAdjacentPair F₁ F₂ H) (hE : IsFamilyPair F₁ F₂ E)
    (hEc : IsClosed (E.sub : Set E.carrier)) (hx₀ : ∀ g : G, g • x₀ = x₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀) :
    ∃! b, ∀ c, display_II_7_3_universal (X := X) hx₀ hy₀ hEc
      (hF.sub_notMem_fixedPoints hF₂ hE) c = b := by
  obtain ⟨e⟩ := fixedPoints_equiv_universalSpace hG hF hF₁ hF₂ hE.space
  exact ⟨_, fun c => weylSmashClass_eq hy₀ hx₀ hEc _ c e.toFun, fun b hb => (hb e.toFun).symm⟩

/-- **Proposition II.(7.4)** (p. 152). Let `𝔉₁ ⊇ 𝔉₂` be open `H`-adjacent families for the compact
Lie group `G`. Let `X` be a pointed Hausdorff `G`-space such that the isotropy groups of `X` apart
from the base point belong to `𝔉₁`, the open subsets of `X` and `I × X` are paracompact, and
`X' ⊆ X` and `I × X' ∪ ∂I × X ⊆ I × X` are `G`-neighbourhood retracts, where `X'` consists of the
points whose isotropy group contains a conjugate of `H`. Then the map
`b : [X, E𝔉₁/E𝔉₂ ∧ Y]⁰_G → [X^H, EW⁺ ∧ Y^H]⁰_W` of (7.3) is bijective. -/
theorem proposition_II_7_4_universal [ContinuousSMul G X] [T2Space X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {F₁ F₂ : Set (Subgroup G)}
    (hF₁ : IsIsotropyFamily F₁) (hF₂ : IsOpenFamily F₂) (hF : IsAdjacentPair F₁ F₂ H)
    (hE : IsFamilyPair F₁ F₂ E) (hEc : IsClosed (E.sub : Set E.carrier))
    (hx₀ : ∀ g : G, g • x₀ = x₀) (hy₀ : ∀ g : G, g • y₀ = y₀)
    (hX : ∀ x : X, x ≠ x₀ → MulAction.stabilizer G x ∈ F₁) (hXp : HereditarilyParacompact X)
    (hXIp : HereditarilyParacompact (unitInterval × X))
    (hr : IsGNeighborhoodRetract (fixedSaturation H X))
    (hrI : @IsGNeighborhoodRetract G _ (unitInterval × X) _
      (@Prod.mulAction _ _ _ _ (trivialIntervalAction G) _) (cylinderSaturation H X))
    (c : EquivariantMap (NormalizerQuotient H) (MulAction.fixedPoints H E.carrier)
      (MilnorJoin (NormalizerQuotient H))) :
    Function.Bijective (display_II_7_3_universal (X := X) hx₀ hy₀ hEc
      (hF.sub_notMem_fixedPoints hF₂ hE) c) :=
  (bijective_weylSmashClass_iff hy₀ hx₀ hEc _
    (fixedPoints_equiv_universalSpace hG hF hF₁ hF₂ hE.space).some c).2
      (proposition_II_7_4 hG hF₂ hF hE hEc hx₀ hy₀ hX hXp hXIp hr hrI)

end TomDieck
