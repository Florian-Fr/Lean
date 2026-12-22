module

public import TopComb.TransformationGroups.TubeTheoremCylinder
public import TopComb.TransformationGroups.StraighteningGeneral
public import TopComb.TransformationGroups.AssociatedBundle

/-!
# The second part of the Tube Theorem

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Theorem
V.4.2 (p. 242) and its proof (p. 244). Let `H ⊆ a⁻¹ K a` be closed subgroups of a compact group
`G`, `π = R_a : G/H → G/K` (`TopComb.homogeneousMap`) and `S = S(π)` the group of straightening
homeomorphisms of `M_π` (`TopComb.straighteningSubgroup`). The group `S` preserves the cylinder
structure of `M_π` (`TopComb.preservesCylinder_straighteningSubgroup`): it acts on `G/H` and
`G/K` (`TopComb.TubeTheorem.straighteningSourceAction`, `straighteningTargetAction`, scoped
instances), `π` is `S`-equivariant, and the actions of `G` and `S` on `M_π` commute.

For any `S`-space `P`, the `G`-map `φ = π ×_S P : G/H ×_S P → G/K ×_S P` has mapping cylinder
`M_φ ≅ M_π ×_S P`, equivariantly and over `I × (P/S)` (`TopComb.exists_straighteningCylinder`).
For `P = X` the principal `S`-bundle of the Tube Theorem this is the second part of V.4.2.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti TauCeti.MappingCylinder unitInterval

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H K : Subgroup G}
  (a : G) (ha : ∀ h ∈ H, a * h * a⁻¹ ∈ K)

set_option quotPrecheck false in
local notation "πa" => (homogeneousMap H K a ha).toContinuousMap

/-- **`S(π)` preserves the cylinder structure of `M_π`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 242): the element of `S(π)` given by `n ∈ N(H) ∩ N(a⁻¹ K a)` maps
`[t, g H]` to `[t, g n⁻¹ H]` and `g K` to `g (a n a⁻¹)⁻¹ K`. -/
theorem preservesCylinder_straighteningSubgroup :
    PreservesCylinder (straighteningSubgroup a ha) πa := by
  rintro ⟨l, n, rfl⟩
  refine ⟨⟨fun x : G ⧸ H => ((x.out * (n : G)⁻¹ : G) : G ⧸ H), fun q => ?_⟩,
    ⟨fun y : G ⧸ K => ((y.out * (a * (n : G) * a⁻¹)⁻¹ : G) : G ⧸ K), fun y => ?_⟩⟩
  · obtain ⟨t, x⟩ := q
    have h := straighteningHomOf_apply_mkCyl a ha n t x.out
    rw [QuotientGroup.out_eq'] at h
    exact h
  · have h := straighteningHomOf_apply_mkBase a ha n y.out
    rw [QuotientGroup.out_eq'] at h
    exact h

/-- **The actions of `G` and `S(π)` on `M_π` commute**: the elements of `S(π)` are equivariant. -/
theorem smulCommClass_straighteningSubgroup :
    SMulCommClass G (straighteningSubgroup a ha) (MappingCylinder πa) :=
  ⟨fun g l m => ((mem_equivariantHomeomorphOver.1
    (l : equivariantHomeomorphOver G (TopComb.MappingCylinder.height πa)).2).1 g m).symm⟩

namespace TubeTheorem

/-- The action of `S(π)` on `G/H`: `n` acts by `g H ↦ g n⁻¹ H`. -/
scoped instance straighteningSourceAction : MulAction (straighteningSubgroup a ha) (G ⧸ H) :=
  (preservesCylinder_straighteningSubgroup a ha).sourceAction

/-- The action of `S(π)` on `G/K`: `n` acts by `g K ↦ g (a n a⁻¹)⁻¹ K`. -/
scoped instance straighteningTargetAction : MulAction (straighteningSubgroup a ha) (G ⧸ K) :=
  (preservesCylinder_straighteningSubgroup a ha).targetAction

end TubeTheorem

open scoped TubeTheorem

theorem straighteningSubgroup_smul_mkCyl (l : straighteningSubgroup a ha) (q : I × G ⧸ H) :
    l • mkCyl πa q = mkCyl πa (q.1, l • q.2) :=
  (preservesCylinder_straighteningSubgroup a ha).smul_mkCyl l q

theorem straighteningSubgroup_smul_mkBase (l : straighteningSubgroup a ha) (y : G ⧸ K) :
    l • mkBase πa y = mkBase πa (l • y) :=
  (preservesCylinder_straighteningSubgroup a ha).smul_mkBase l y

/-- **`π` is `S(π)`-equivariant.** -/
theorem homogeneousMap_straighteningSubgroup_smul (l : straighteningSubgroup a ha) (x : G ⧸ H) :
    homogeneousMap H K a ha (l • x) = l • homogeneousMap H K a ha x :=
  (preservesCylinder_straighteningSubgroup a ha).map_smul l x

theorem smulCommClass_straighteningSubgroup_source :
    SMulCommClass G (straighteningSubgroup a ha) (G ⧸ H) :=
  have := smulCommClass_straighteningSubgroup a ha
  (preservesCylinder_straighteningSubgroup a ha).smulCommClass_source
    (fun g q => TopComb.MappingCylinder.smul_mkCyl g q.1 q.2)

theorem smulCommClass_straighteningSubgroup_target :
    SMulCommClass G (straighteningSubgroup a ha) (G ⧸ K) :=
  have := smulCommClass_straighteningSubgroup a ha
  (preservesCylinder_straighteningSubgroup a ha).smulCommClass_target
    (fun g y => TopComb.MappingCylinder.smul_mkBase g y)

variable (P : Type*) [TopologicalSpace P] [MulAction (straighteningSubgroup a ha) P]

attribute [local instance] smulCommClass_straighteningSubgroup
  smulCommClass_straighteningSubgroup_source
  smulCommClass_straighteningSubgroup_target balancedProductSMulLeft
  continuousConstSMul_balancedProductSMulLeft

/-- **The `G`-map `φ = π ×_S P : G/H ×_S P → G/K ×_S P`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 244), for the action `g [x, p] = [g x, p]` of `G`. -/
def straighteningBalancedMap :
    EquivariantMap G (BalancedProduct (straighteningSubgroup a ha) (G ⧸ H) P)
      (BalancedProduct (straighteningSubgroup a ha) (G ⧸ K) P) :=
  balancedEquivariantMap P (homogeneousMap H K a ha)
    (homogeneousMap_straighteningSubgroup_smul a ha)

variable [CompactSpace G] (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))

include hH hK in
/-- **`M_{π ×_S P} ≅ M_π ×_S P`** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.4.2, second part, and its proof, p. 244). For closed `H ⊆ a⁻¹ K a` in a compact group
`G` and any `S(π)`-space `P` with an `S(π)`-invariant map `p : P → B`, the mapping cylinder of
`φ = π ×_S P` is equivalent to `M_π ×_S P` by a `G`-homeomorphism `Θ` over `I × B`: if
`Θ(m) = [z, x]`, then `m` and `z` have the same height and `m` lies over `p(x)` (through the
retraction `M_φ → G/K ×_S P`). -/
theorem exists_straighteningCylinder {B : Type*} (p : P → B)
    (hp : ∀ (l : straighteningSubgroup a ha) x, p (l • x) = p x) :
    ∃ Θ : EquivariantHomeomorph G
      (MappingCylinder (straighteningBalancedMap a ha P).toContinuousMap)
      (BalancedProduct (straighteningSubgroup a ha) (MappingCylinder πa) P),
      ∀ m z x, Θ m = BalancedProduct.mk _ z x →
        TopComb.MappingCylinder.height _ m = TopComb.MappingCylinder.height πa z ∧
        balancedProj _ _ p (proj _ m) = p x := by
  have : IsClosed (H : Set G) := hH
  have : IsClosed (K : Set G) := hK
  have := smulCommClass_straighteningSubgroup a ha
  have hcyl := (preservesCylinder_straighteningSubgroup a ha).smul_mkCyl
  have hbase := (preservesCylinder_straighteningSubgroup a ha).smul_mkBase
  refine ⟨balancedCylinderEquivariantHomeomorph (homogeneousMap H K a ha)
    (homogeneousMap_straighteningSubgroup_smul a ha) hcyl hbase, fun m z x hz => ⟨?_, ?_⟩⟩
  · exact balancedCylinderHomeomorph_height (homogeneousMap_straighteningSubgroup_smul a ha)
      hcyl hbase m hz
  · exact balancedCylinderHomeomorph_proj (homogeneousMap_straighteningSubgroup_smul a ha)
      hcyl hbase p hp m hz

end TopComb
