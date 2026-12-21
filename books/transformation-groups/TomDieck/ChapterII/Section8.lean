module

public import TopComb.TransformationGroups.NeighborhoodRetractEmbedding
public import TopComb.BurnsideRing.Basic

/-!
# Chapter II, Section 8: the Burnside ring and stable homotopy

T. tom Dieck, *Transformation Groups*, II §8, pp. 155–160.

* Proposition (8.6): a `G`-ENR embedded equivariantly in a `G`-module is a `G`-retract of a
  neighbourhood. A `G`-ENR is lib's `TopComb.IsOrthogonalNeighborhoodRetract` (an equivariant
  retract of an invariant open set of an orthogonal representation; every representation of a
  compact group is orthogonal for an invariant inner product), and the `G`-module is a continuous
  orthogonal representation `ρ' : G → O(k)` on `ℝᵏ`, acting through `TopComb.orthogonalOp`.
* The Burnside ring for finite `G` (p. 157): for a finite group, finite `G`-sets are the compact
  `G`-ENRs of dimension `0`, `χ(X^H) = |X^H|`, and the book's `A(G)` (classes under equality of
  all `χ(X^H)`) is `TopComb.BurnsideRing G`; the degree function `δ` restricted to `A(G)` is the
  injective ring homomorphism of marks into `C(G)` (`burnsideRing_classOf_eq_iff_card_fixedPoints`,
  `burnsideRing_degreeFunction_injective`).
-/

@[expose] public section

open TopComb TopComb.BurnsideRing MulAction

namespace TomDieck

/-- **Proposition (8.6)** (p. 158). If `X` is a `G`-ENR (`G` compact) and `i : X → W` a
`G`-embedding into a `G`-module `W`, then `i X` is a `G`-retract of a neighbourhood: there are an
invariant open `O ⊇ i X` and an equivariant retraction `R : O → i X`. -/
theorem proposition_II_8_6 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {X : Type*} [TopologicalSpace X] [MulAction G X]
    (hX : IsOrthogonalNeighborhoodRetract G X) {k : ℕ}
    (ρ' : G →* Matrix.orthogonalGroup (Fin k) ℝ) (hρ' : Continuous ρ')
    {i : X → EuclideanSpace ℝ (Fin k)} (hi : Topology.IsEmbedding i)
    (hiG : ∀ (g : G) (x : X), i (g • x) = orthogonalOp ρ' g (i x)) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin k)))
      (R : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)),
      IsOpen O ∧ Set.range i ⊆ O ∧ (∀ g : G, ∀ v ∈ O, orthogonalOp ρ' g v ∈ O) ∧
        ContinuousOn R O ∧ Set.MapsTo R O (Set.range i) ∧ (∀ v ∈ Set.range i, R v = v) ∧
        ∀ g : G, ∀ v ∈ O, R (orthogonalOp ρ' g v) = orthogonalOp ρ' g (R v) :=
  exists_equivariant_retraction_of_isOrthogonalNeighborhoodRetract hX ρ' hρ' hi hiG

universe u

variable {G : Type u} [Group G] [Finite G]

/-- **The Burnside ring for finite `G`** (p. 157): two finite `G`-sets (compact `G`-ENRs of
dimension `0`, with `χ(X^H) = |X^H|`) define the same element of `A(G)` if and only if
`χ(X^H) = χ(Y^H)` for all subgroups `H`. -/
theorem burnsideRing_classOf_eq_iff_card_fixedPoints (S T : Type u) [MulAction G S]
    [MulAction G T] [Finite S] [Finite T] :
    classOf S = (classOf T : BurnsideRing G) ↔
      ∀ H : Subgroup G, Nat.card (fixedPointsSet H S) = Nat.card (fixedPointsSet H T) := by
  refine ⟨fun h H => ?_, fun h => ext_mark fun H => ?_⟩
  · have := congrArg (mark H) h
    rw [mark_classOf, mark_classOf] at this
    exact_mod_cast this
  · rw [mark_classOf, mark_classOf, h H]

/-- **The degree function on `A(G)` for finite `G`** (p. 156–157): `δ : A(G) → C(G)`,
`x ↦ ((H) ↦ φ_H(x))`, is an injective ring homomorphism into the ring `C(G)` of integer functions
on the conjugacy classes of subgroups. -/
theorem burnsideRing_degreeFunction_injective :
    Function.Injective (ghostHom : BurnsideRing G →+* (OrbitType G → ℤ)) :=
  ghostHom_injective

end TomDieck
