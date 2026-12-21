module

public import TopComb.TransformationGroups.TorusCircleActions

/-!
# Chapter IV, Section 9: actions on tori

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Theorem IV.9.2 (p. 215), the freeness part of Theorem IV.9.3 (p. 216) and Lemma IV.9.4
(p. 216).

Encodings. The torus `Tᵏ = ℝᵏ/ℤᵏ` is `Fin k → AddCircle (1 : ℝ)`; its universal covering is
`TopComb.Torus.cover k : EuclideanSpace ℝ (Fin k) → Tᵏ`, with the translations by `ℤᵏ` as deck
transformations. A compact Lie group is a compact group `G : Type` with
`TopologicalGroup.IsFiniteDimRealLieGroup G`, acting continuously (`ContinuousSMul`); an action
is effective when it is faithful (`FaithfulSMul`). An element `g` fixing `x` acts on
`π₁(Tᵏ, x)` by the map induced by `y ↦ g y` (`FundamentalGroup.mapOfEq`), and `G` acts
effectively on `π₁(Tᵏ, x)` when `g` is determined by this map. The circle group is Mathlib's
`Circle`, the orbit `S(x)` is the subspace `MulAction.orbit Circle x` with base point `x`, and the
map `π₁(S(x), x) → π₁(Tᵏ, x)` is the one induced by the inclusion.

* Theorem IV.9.2: `theorem_IV_9_2`.
* Theorem IV.9.3, the action is free: `theorem_IV_9_3_free` (a compact connected Lie group `G`
  is given by `[ConnectedSpace G]`, and "the action is free" means that `g • x = x` only if
  `g = 1`).
* Lemma IV.9.4: `lemma_IV_9_4`.
-/

@[expose] public section

open Function

namespace CompactTransformationGroups

/-- **Theorem IV.9.2** (p. 215). If `G` is a compact Lie group acting effectively on `M = Tᵏ` with
a stationary point `x ∈ M`, then `G` acts effectively on `π₁(M, x)`: the map sending `g` to the
automorphism of `π₁(M, x)` induced by `y ↦ g y` is injective. -/
theorem theorem_IV_9_2 {k : ℕ} {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [MulAction G (Fin k → AddCircle (1 : ℝ))]
    [ContinuousSMul G (Fin k → AddCircle (1 : ℝ))] [FaithfulSMul G (Fin k → AddCircle (1 : ℝ))]
    {x : Fin k → AddCircle (1 : ℝ)} (hx : ∀ g : G, g • x = x) :
    Injective fun g : G ↦ FundamentalGroup.mapOfEq ⟨(g • ·), continuous_const_smul g⟩ (hx g) :=
  TopComb.Torus.injective_mapOfEq hG hx

/-- **Theorem IV.9.3**, the action is free (p. 216). If `G` is a compact connected Lie group
acting effectively on `M = Tᵏ`, then the action is free: `g x = x` implies `g = 1`. As in the
book, Theorem IV.9.2 is applied to the isotropy group of `x`. The other conclusion of Theorem
IV.9.3, that `G` is a torus, is not formalized. -/
theorem theorem_IV_9_3_free {k : ℕ} {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [ConnectedSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [MulAction G (Fin k → AddCircle (1 : ℝ))] [ContinuousSMul G (Fin k → AddCircle (1 : ℝ))]
    [FaithfulSMul G (Fin k → AddCircle (1 : ℝ))] :
    ∀ (g : G) (x : Fin k → AddCircle (1 : ℝ)), g • x = x → g = 1 :=
  fun _ _ hgx ↦ TopComb.Torus.eq_one_of_smul_eq hG hgx

/-- **Lemma IV.9.4** (p. 216). If the circle group `S` acts effectively on `M = Tᵏ`, then, for any
`x ∈ M`, the inclusion `S(x) → M` induces a monomorphism `π₁(S(x), x) → π₁(M, x)`. -/
theorem lemma_IV_9_4 {k : ℕ} [MulAction Circle (Fin k → AddCircle (1 : ℝ))]
    [ContinuousSMul Circle (Fin k → AddCircle (1 : ℝ))]
    [FaithfulSMul Circle (Fin k → AddCircle (1 : ℝ))] (x : Fin k → AddCircle (1 : ℝ)) :
    Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(MulAction.orbit Circle x, Fin k → AddCircle (1 : ℝ)))
      ⟨x, MulAction.mem_orbit_self x⟩) :=
  TopComb.Torus.injective_fundamentalGroup_map_orbit x

end CompactTransformationGroups
