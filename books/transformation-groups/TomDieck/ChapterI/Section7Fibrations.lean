module

public import TopComb.TransformationGroups.EquivariantFibration.OrbitTypes
public import TopComb.TransformationGroups.EquivariantFibration.FiberHomotopyEquivalence

/-!
# Chapter I, Section 7: equivariant fibrations

The definition of a `G`-fibration (p. 53) and Exercises 4–9 of (7.5) (pp. 53–54) of T. tom Dieck,
*Transformation Groups*. A `G`-fibration is `TopComb.IsEquivariantFibration`: a `G`-map with the
homotopy lifting property for all `G`-spaces `X`. Homotopies are maps on `[0, 1] × X`, where the
book writes `X × I`. `TopComb.IsEquivariantFibration.{w} p` refers to the test spaces `X` in the
universe `w`; each statement says which universes occur.

A subspace `p⁻¹(V)` for a `G`-subset `V` of the base is `TopComb.equivariantPreimage p V`, and the
map `p⁻¹(V) → V` is `EquivariantMap.restrictPreimage p V`. The set `B^H` with its action of the
normalizer `NH` is `TopComb.fixedSubMulAction H B`. A compact Lie group is a compact topological
group with `TopologicalGroup.IsFiniteDimRealLieGroup`. A numerable covering `(V_j)` is given with a
locally finite partition of unity `(ρ_j)` such that `{ρ_j ≠ 0} ⊆ V_j`.
-/

@[expose] public section

open Set Topology unitInterval MulAction TopComb

universe w u v

namespace TomDieck

variable {G : Type*} [Group G] [TopologicalSpace G]

section Definition

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
  [MulAction G B]

/-- **The definition of a `G`-fibration** (p. 53). A `G`-map `p : E → B` is a `G`-fibration if for
all `G`-spaces `X`, all `G`-maps `f : X → E` and all `G`-homotopies `φ` with `φ(0, x) = p f(x)`
there is a `G`-homotopy `Φ` with `p Φ = φ` and `Φ(0, x) = f(x)`. The spaces `X` are those in the
universe `w`. -/
theorem definition_I_7_fibration (p : EquivariantMap G E B) :
    IsEquivariantFibration.{w} p ↔
      ∀ (X : Type w) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
        (f : EquivariantMap G X E) (φ : C(I × X, B)),
        (∀ (g : G) t x, φ (t, g • x) = g • φ (t, x)) → (∀ x, φ (0, x) = p (f x)) →
          ∃ Φ : C(I × X, E), (∀ (g : G) t x, Φ (t, g • x) = g • Φ (t, x)) ∧
            (∀ z, p (Φ z) = φ z) ∧ ∀ x, Φ (0, x) = f x :=
  Iff.rfl

variable [ContinuousSMul G E] [ContinuousSMul G B]

/-- **The definition of a `G`-fibration** (p. 53), the choice of the universe. If `p : E → B` has
the homotopy lifting property for the `G`-spaces in the universe of `E` and `B`, it has it for the
`G`-spaces in every universe. -/
theorem definition_I_7_fibration_universe {p : EquivariantMap G E B}
    (hp : IsEquivariantFibration.{max u v} p) : IsEquivariantFibration.{w} p :=
  hp.up

/-- **Exercise I.(7.5).4 (i)** (p. 53). If `p : E → B` is a `G`-fibration and `H` a subgroup of
`G`, the map `p^H : E^H → B^H` is an ordinary fibration. -/
theorem exercise_I_7_5_4_i {p : EquivariantMap G E B} (hp : IsEquivariantFibration.{max u v} p)
    (H : Subgroup G) :
    TauCeti.IsHurewiczFibration.{w} fun e : fixedPoints H E =>
      (⟨p e, p.apply_mem_fixedPoints e.2⟩ : fixedPoints H B) :=
  hp.isHurewiczFibration_fixedPoints H

/-- **Exercise I.(7.5).4 (ii)** (p. 53). A `G`-fibration is an `H`-fibration for every subgroup
`H`. -/
theorem exercise_I_7_5_4_ii {p : EquivariantMap G E B} (hp : IsEquivariantFibration.{max u v} p)
    (H : Subgroup G) : IsEquivariantFibration.{w} (p.restrictSubgroup H) :=
  hp.restrictSubgroup H

/-- **Exercise I.(7.5).4 (iii)** (p. 53). If `p : E → B` is a `G`-fibration and `H` a subgroup of
`G`, the restriction `p⁻¹(B^H) → B^H` is an `NH`-fibration. -/
theorem exercise_I_7_5_4_iii {p : EquivariantMap G E B} (hp : IsEquivariantFibration.{max u v} p)
    (H : Subgroup G) :
    IsEquivariantFibration.{w} ((p.restrictSubgroup
      (Subgroup.normalizer (H : Set G))).restrictPreimage (fixedSubMulAction H B)) :=
  (hp.restrictSubgroup _).restrictPreimage _

end Definition

section Numerable

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
  [MulAction G B] {ι : Type*}

/-- **Exercise I.(7.5).5** (pp. 53–54). Let `G` be a compact group, `p : E → B` a `G`-map and
`(V_j)` a numerable covering of `B` by `G`-sets. If the restrictions `p⁻¹(V_j) → V_j` are
`G`-fibrations, `p` is a `G`-fibration. The test spaces of the hypothesis and of the conclusion are
those of the same universe `w`, which is arbitrary. -/
theorem exercise_I_7_5_5 [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G B]
    {p : EquivariantMap G E B} (V : ι → SubMulAction G B) (ρ : PartitionOfUnity ι B)
    (hρV : ∀ j, Function.support (ρ j) ⊆ V j)
    (hp : ∀ j, IsEquivariantFibration.{w} (p.restrictPreimage (V j))) :
    IsEquivariantFibration.{w} p :=
  isEquivariantFibration_of_partitionOfUnity_of_compactSpace V ρ hρV hp

/-- **Exercise I.(7.5).5** (pp. 53–54) for an arbitrary topological group `G`, when the functions
`ρ_j` of the partition of unity are `G`-invariant. -/
theorem exercise_I_7_5_5_invariant {p : EquivariantMap G E B} (V : ι → SubMulAction G B)
    (ρ : PartitionOfUnity ι B) (hρ : ∀ j (g : G) b, ρ j (g • b) = ρ j b)
    (hρV : ∀ j, Function.support (ρ j) ⊆ V j)
    (hp : ∀ j, IsEquivariantFibration.{w} (p.restrictPreimage (V j))) :
    IsEquivariantFibration.{w} p :=
  isEquivariantFibration_of_partitionOfUnity V ρ hρ hρV hp

end Numerable

section Lie

variable [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {E : Type u}
  [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
include hG

/-- **Exercise I.(7.5).6** (p. 54). Let `G` be a compact Lie group and `E` a completely regular
`G`-space with orbits only of type `G/H`, such that `E/G` is paracompact. Then `E → E/G` is a
`G`-fibration, where `G` acts trivially on `E/G`. Test spaces in every universe are allowed. -/
theorem exercise_I_7_5_6 [CompletelyRegularSpace E] [T2Space E]
    [ParacompactSpace (orbitRel.Quotient G E)] {H : Subgroup G}
    (hE : ∀ x : E, IsOrbitOfType (orbit G x) H) :
    letI : MulAction G (orbitRel.Quotient G E) := trivialMulAction G _
    IsEquivariantFibration.{w} (equivariantOrbitMap G E) :=
  isEquivariantFibration_orbitMap hG hE

/-- **Exercise I.(7.5).7** (p. 54). Let `H` be a closed subgroup of the compact Lie group `G`. Any
`G`-map `p : E → G/H` is a `G`-fibration. Test spaces in every universe are allowed. -/
theorem exercise_I_7_5_7 (H : Subgroup G) (hH : IsClosed (H : Set G))
    (p : EquivariantMap G E (G ⧸ H)) : IsEquivariantFibration.{w} p :=
  isEquivariantFibration_of_homogeneous hG H hH p

/-- **Exercise I.(7.5).8** (p. 54). Let `G` be a compact Lie group, `H` a closed subgroup and
`p : E → B` a `G`-map into a Hausdorff `G`-space `B` which has only orbits of type `G/H`. Then `p`
is a `G`-fibration if and only if `p⁻¹(B^H) → B^H` is an `NH`-fibration. The numerability of
`B^H → B^H/NH` is not used. -/
theorem exercise_I_7_5_8 [IsTopologicalGroup G] {H : Subgroup G} (hH : IsClosed (H : Set G))
    {B : Type v} [TopologicalSpace B] [T2Space B] [MulAction G B] [ContinuousSMul G B]
    (hB : ∀ b : B, IsOrbitOfType (orbit G b) H) (p : EquivariantMap G E B) :
    IsEquivariantFibration.{max u v} p ↔
      IsEquivariantFibration.{max u v} ((p.restrictSubgroup
        (Subgroup.normalizer (H : Set G))).restrictPreimage (fixedSubMulAction H B)) :=
  isEquivariantFibration_iff_fixedSubMulAction hG hH hB p

end Lie

section FibreHomotopyEquivalence

variable {E E' B : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  [MulAction G E] [MulAction G E'] [MulAction G B] [ContinuousConstSMul G E'] {ι : Type*}

/-- **Exercise I.(7.5).9** (p. 54). Let `G` be a compact group, `p : E → B` and `p' : E' → B`
`G`-maps, `f : E → E'` a `G`-map over `B` and `(V_j)` a numerable covering of `B` by `G`-sets. If
the maps `p⁻¹(V_j) → p'⁻¹(V_j)` induced by `f` are `G`-fibre homotopy equivalences, `f` is a
`G`-fibre homotopy equivalence. -/
theorem exercise_I_7_5_9 [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G B]
    {p : EquivariantMap G E B} {p' : EquivariantMap G E' B} {f : EquivariantMap G E E'}
    (hf : ∀ x, p' (f x) = p x) (V : ι → SubMulAction G B) (ρ : PartitionOfUnity ι B)
    (hρV : ∀ j, Function.support (ρ j) ⊆ V j)
    (h : ∀ j, IsEquivariantFiberHomotopyEquiv (p.restrictPreimage (V j))
      (p'.restrictPreimage (V j)) (equivariantRestrictOver f hf (V j))) :
    IsEquivariantFiberHomotopyEquiv p p' f :=
  isEquivariantFiberHomotopyEquiv_of_partitionOfUnity_of_compactSpace hf V ρ hρV h

end FibreHomotopyEquivalence

end TomDieck
