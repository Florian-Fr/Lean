module

public import TopComb.TransformationGroups.TorusCircleActions
public import TopComb.TransformationGroups.ToralGroupActions
public import TopComb.TransformationGroups.ToralProduct

/-!
# Chapter IV, Section 9: actions on tori

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Theorems IV.9.2 (p. 215) and IV.9.3, Lemma IV.9.4 and Theorem IV.9.5 (p. 216).

Encodings. The torus `Tᵏ = ℝᵏ/ℤᵏ` is `Fin k → AddCircle (1 : ℝ)`; its universal covering is
`TopComb.Torus.cover k : EuclideanSpace ℝ (Fin k) → Tᵏ`, with the translations by `ℤᵏ` as deck
transformations. A compact Lie group is a compact group `G : Type` with
`TopologicalGroup.IsFiniteDimRealLieGroup G`, acting continuously (`ContinuousSMul`); an action
is effective when it is faithful (`FaithfulSMul`). An element `g` fixing `x` acts on
`π₁(Tᵏ, x)` by the map induced by `y ↦ g y` (`FundamentalGroup.mapOfEq`), and `G` acts
effectively on `π₁(Tᵏ, x)` when `g` is determined by this map. The circle group is Mathlib's
`Circle`, the orbit `S(x)` is the subspace `MulAction.orbit Circle x` with base point `x`, and the
map `π₁(S(x), x) → π₁(Tᵏ, x)` is the one induced by the inclusion. "`G` is a torus" means that `G`
is isomorphic as a topological group to `(S¹)ʳ` for some `r`. A toral group is a compact connected
commutative group `G : Type` with `TopologicalGroup.IsFiniteDimRealLieGroup G` (a torus, by
Theorem 0.5.4). The orbit space `M*` is `MulAction.orbitRel.Quotient G M`. "The orbit map
`M → M*` is a trivial principal `G`-fibration, `M ≈ G × M*` with trivial action on `M*`" is a
homeomorphism `e : M ≅ G × M*` whose second component is the orbit map and which carries `g x` to
`(g e(x)₁, e(x)₂)`.

* Theorem IV.9.2: `theorem_IV_9_2`.
* Theorem IV.9.3: `theorem_IV_9_3`, and the freeness part alone, `theorem_IV_9_3_free` (a compact
  connected Lie group `G` is given by `[ConnectedSpace G]`, and "the action is free" means that
  `g • x = x` only if `g = 1`).
* Lemma IV.9.4: `lemma_IV_9_4`.
* Theorem IV.9.5: `theorem_IV_9_5`.

The proof of the torus conclusion is not the book's. The book passes to a covering group of `G`
acting on `ℝᵏ`, applies Theorem III.7.11 to a cyclic subgroup of prime order of a compact
subgroup, and concludes by Theorem 0.6.10. Here the universal covering group `G̃` acts on `ℝᵏ`, the
Haar averaging argument behind Theorem 0.6.10 gives a compact subgroup `K ⊂ G̃` containing every
commutator and meeting `π₁(G)` in a finite group, and the image of `K` in `G`, which acts
effectively on `ℝᵏ` with orbits of bounded diameter, is trivial by Corollary III.9.7; so `G` is
commutative, and a torus by Theorem 0.5.4.

The proof of Theorem IV.9.5 is not the book's either: there are no classifying spaces, Gysin
sequence or obstruction theory. The action of `G ≅ (S¹)ʳ` lifts to an action of `ℝʳ` on `ℝᵏ`
(Theorem I.9.1) in which `ℤʳ` acts by translations `L : ℤʳ → ℤᵏ`; Theorem III.7.11 on `ℝᵏ` and the
freeness of the action show that `L` has a left inverse, and averaging over `(S¹)ʳ` with Haar
measure gives an equivariant map `M → G`, which splits `M`.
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
book, Theorem IV.9.2 is applied to the isotropy group of `x`. Both conclusions of Theorem IV.9.3
together are `theorem_IV_9_3`. -/
theorem theorem_IV_9_3_free {k : ℕ} {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [ConnectedSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [MulAction G (Fin k → AddCircle (1 : ℝ))] [ContinuousSMul G (Fin k → AddCircle (1 : ℝ))]
    [FaithfulSMul G (Fin k → AddCircle (1 : ℝ))] :
    ∀ (g : G) (x : Fin k → AddCircle (1 : ℝ)), g • x = x → g = 1 :=
  fun _ _ hgx ↦ TopComb.Torus.eq_one_of_smul_eq hG hgx

/-- **Theorem IV.9.3** (p. 216). If `G` is a compact connected Lie group acting effectively on
`M = Tᵏ`, then `G` is a torus, `G ≅ (S¹)ʳ`, and the action is free: `g x = x` implies `g = 1`. -/
theorem theorem_IV_9_3 {k : ℕ} {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [ConnectedSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [MulAction G (Fin k → AddCircle (1 : ℝ))] [ContinuousSMul G (Fin k → AddCircle (1 : ℝ))]
    [FaithfulSMul G (Fin k → AddCircle (1 : ℝ))] :
    (∃ r : ℕ, Nonempty (G ≃ₜ* (Fin r → Circle))) ∧
      ∀ (g : G) (x : Fin k → AddCircle (1 : ℝ)), g • x = x → g = 1 :=
  ⟨TopComb.Torus.exists_continuousMulEquiv_pi_circle_of_faithfulSMul (k := k) hG,
    theorem_IV_9_3_free hG⟩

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

/-- **Theorem IV.9.5** (p. 216). If a toral group `G` acts effectively on `M = Tᵏ`, then the orbit
map `M → M*` is a trivial principal `G`-fibration: there is a homeomorphism `e : M ≅ G × M*` over
`M*` (the second component of `e x` is the orbit of `x`), equivariant for the action of `G` on
`G × M*` by translation on the first factor and trivially on `M*`. -/
theorem theorem_IV_9_5 {k : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsMulCommutative G]
    [CompactSpace G] [ConnectedSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [MulAction G (Fin k → AddCircle (1 : ℝ))] [ContinuousSMul G (Fin k → AddCircle (1 : ℝ))]
    [FaithfulSMul G (Fin k → AddCircle (1 : ℝ))] :
    ∃ e : (Fin k → AddCircle (1 : ℝ)) ≃ₜ
        G × MulAction.orbitRel.Quotient G (Fin k → AddCircle (1 : ℝ)),
      (∀ x, (e x).2 = Quotient.mk _ x) ∧ ∀ (g : G) x, e (g • x) = (g * (e x).1, (e x).2) :=
  TopComb.Torus.exists_homeomorph_prod_orbitRel_quotient hG

end CompactTransformationGroups
