module

public import TopComb.EquivariantHomotopy.HomotopyRep.RepresentationGroup

/-!
# Chapter II, Section 10. Homotopy representation groups

The groups `J(G, 𝔄)` of (10.7) for the categories of p. 170, with the dimension homomorphism
(10.9), its kernel (10.10) and the orientation homomorphisms (10.11). The categories of complexes
are treated for finite groups, the linear one for all topological groups.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb TopComb.HomotopyRep

universe u

/-- **Definition II(10.7)** (p. 170). The Grothendieck group `J(G, 𝔄)` of the monoid `J⁺(G, 𝔄)`
of G-homotopy types in the category `𝔄`, with addition given by the join. -/
abbrev definition_II_10_7 {G : Type u} [Group G] [TopologicalSpace G]
    (A : AddSubmonoid (GHType G)) : Type (u + 1) :=
  RepGroup A

/-- **Definition II(10.7)**. `J⁺(G, 𝔏)` for the spheres of orthogonal representations. -/
abbrev definition_II_10_7_linear (G : Type u) [Group G] [TopologicalSpace G] :
    AddSubmonoid (GHType G) := linearTypes G

section Categories

variable (G : Type u) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-- **Definition II(10.7)**. `J⁺(G, 𝔥^∞)` for the homotopy representations. -/
abbrev definition_II_10_7_infinite : AddSubmonoid (GHType G) := homotopyTypes G

/-- **Definition II(10.7)**. `J⁺(G, 𝔥)` for the finite homotopy representations. -/
abbrev definition_II_10_7_finite : AddSubmonoid (GHType G) := finiteHomotopyTypes G

/-- **Definition II(10.7)**. `J⁺(G, 𝔥̃^∞)` for the generalized homotopy representations. -/
abbrev definition_II_10_7_generalized : AddSubmonoid (GHType G) := generalizedTypes G

/-- **Definition II(10.7)**. `J⁺(G, 𝔥̃)` for the finite generalized homotopy representations. -/
abbrev definition_II_10_7_finiteGeneralized : AddSubmonoid (GHType G) := finiteGeneralizedTypes G

/-- **Display II(10.8)** (p. 170), the square of the four categories of homotopy
representations. -/
theorem display_II_10_8 :
    (RepGroup.map (homotopyTypes_le G)).comp (RepGroup.map (finiteHomotopyTypes_le G)) =
      (RepGroup.map (finiteGeneralizedTypes_le G)).comp
        (RepGroup.map (finiteHomotopyTypes_le_finiteGeneralizedTypes G)) :=
  (RepGroup.map_comp _ _).trans (RepGroup.map_comp _ _).symm

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

/-- **Display II(10.9)** (p. 170). The dimension homomorphism `Dim : V^∞(G) → C'(G)` for a finite
group, with `C'(G) = C(ψ(G), ℤ)`. -/
def display_II_10_9 : RepGroup (homotopyTypes G) →+ C(SubgroupClassSpace G, ℤ) :=
  continuousDim ((homotopyTypes_le G).trans (generalizedTypes_le G))

/-- **Display II(10.10)** (p. 170). The group `v^∞(G)`, the kernel of the dimension
homomorphism. -/
def display_II_10_10 : AddSubgroup (RepGroup (homotopyTypes G)) := (display_II_10_9 G).ker

end Categories

section Homomorphisms

variable {G : Type u} [Group G] [TopologicalSpace G] {A : AddSubmonoid (GHType G)}
  (hA : A ≤ sphereTypes G)

/-- **Display II(10.9)** for each of the categories and every topological group, with values in
the functions on conjugacy classes of closed subgroups. -/
def display_II_10_9_category [IsTopologicalGroup G] :
    RepGroup A →+ (SubgroupClassSpace G → ℤ) := Dim hA

/-- **Display II(10.9)**. The value at the class of `X` is the dimension function of `X`. -/
theorem display_II_10_9_of [IsTopologicalGroup G] {X : GSpaceCat G}
    (hX : GHType.mk (G := G) X ∈ A) {d : Subgroup G → ℕ} (hd : HasDimensions X d)
    (H : SubgroupSpace G) :
    display_II_10_9_category hA (RepGroup.of ⟨GHType.mk X, hX⟩) (.mk H) = d H.toSubgroup :=
  Dim_of hA hX hd H

/-- **Display II(10.11)** (p. 171). The homomorphism `e_H : V^∞(G) → Hom(WH, ℤˣ)`, for each of
the categories and every topological group. -/
def display_II_10_11 (H : Subgroup G) (hc : IsClosed (H : Set G)) :
    RepGroup A →+ Additive (NormalizerQuotient H →* ℤˣ) := orientationMap hA H hc

/-- **Display II(10.11)**. The value at the class of `X` is the orientation behaviour of `X`. -/
theorem display_II_10_11_of {X : GSpaceCat G} (hX : GHType.mk (G := G) X ∈ A)
    {d : Subgroup G → ℕ} (hd : HasDimensions X d) (H : Subgroup G) (hc : IsClosed (H : Set G)) :
    (display_II_10_11 hA H hc (RepGroup.of ⟨GHType.mk X, hX⟩)).toMul =
      orientationBehaviour X H (d H) :=
  orientationMap_of hA hX hd H hc

end Homomorphisms

end TomDieck
