module

public import TopComb.TransformationGroups.SecondClassificationOrthogonal

/-!
# The Second Classification Theorem: Section V.6

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Theorem V.6.1, Corollary V.6.2 and Example V.6.3 (pp. 257–258): the proper `G`-spaces over a space
`X` with a collar of its boundary `B`, with orbit type `G/K` over `B` and `G/H` over `X - B` and
regular bundle `ρ = G/H ×_N P`, correspond to `π₀Γ(η|B₁)/Φ₀`; for `X` contractible this set is
`[B, N ⧸ S]/π₀(N)`.

Encodings, as in `CompactTransformationGroups/ChapterV/FirstClassification.lean`: the collar is
`c : TopComb.BoundaryCollar B X` with `X₁ = c.regular`, `N = N(H)/H` is
`TopComb.NormalizerQuotient H` and `S` its subgroup `TopComb.normalizerInfQuotient hHK`, the image
of `N(H) ∩ N(K)`. The principal `N`-bundle `P` over `X₁` is a space with an `N`-action and a
projection `pP` with equivariant charts (`TopComb.HasEquivariantCharts`). "Proper" is the Tube
Theorem with the canonical projection (`TopComb.IsProper`), and `TopComb.ProperSpaceClasses` is the
set of proper Hausdorff `G`-spaces over `X` with regular bundle `ρ`, up to equivalence over `X`.
`π₀Γ(η|B₁)` is the set of sections of `η|B₁ = (N ⧸ S) ×_N P|B₁` up to homotopy through sections,
and `TopComb.SecondClassInvariants` its quotient by the automorphisms `Φ₀` of `P` over `X₁`. The
space `Y(ρ, (Q, f))` of an `S`-reduction `f : Q → P|B₁` is `TopComb.ProperSpaceOver.ofReduction`,
and its section is `TopComb.regularSection`. The base `B` need not be connected.

The book writes `[B, S\N]`; `S\N` is read as `N ⧸ S` through `n ↦ n⁻¹`, whence the inverses in
`corollary_V_6_2` and `example_V_6_3`.

* Theorem V.6.1: `theorem_V_6_1`.
* Corollary V.6.2: `corollary_V_6_2`.
* Example V.6.3, first half: `example_V_6_3_invariant`, `example_V_6_3`,
  `example_V_6_3_orthogonal`.
-/

@[expose] public section

open Set MulAction TopComb Topology Matrix

open scoped TopComb.SecondClassification

namespace CompactTransformationGroups

universe u

attribute [local instance] balancedProductSMulLeft

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type u} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {τ : X → OrbitType G}
  {P : Type u} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  (hP : HasEquivariantCharts (NormalizerQuotient H) pP)

/-- **Theorem V.6.1** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.6.1
(p. 257)). Let `G` be a compact Lie group, `H ⊂ K` closed subgroups and `X` a hereditarily
paracompact Hausdorff space with a collar `c` of its boundary `B`, with orbit type `G/K` over `B`
and `G/H` over `X - B`, and let `ρ = G/H ×_N P`. Then the proper `G`-spaces over `X` with regular
bundle `ρ`, up to equivalence over `X`, correspond to `π₀Γ(η|B₁)/Φ₀`, the class of the section of
an `S`-reduction `f` going to the class of `Y(ρ, (Q, f))`. -/
theorem theorem_V_6_1 [CompactSpace G] [T2Space P] [T2Space X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)
    (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)
    (hX : HereditarilyParacompact X) :
    ∃ Ψ : SecondClassInvariants hHK c hP ≃ ProperSpaceClasses hHK c hP hτH,
      ∀ {Q : Type u} [TopologicalSpace Q] [T2Space Q] [MulAction (normalizerInfQuotient hHK) Q]
        {pQ : Q → B} {f : Q → regularTop c hP}
        (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f),
        Ψ (Quotient.mk _ (Quotient.mk _ (regularSection hf))) =
          Quotient.mk _ (ProperSpaceOver.ofReduction hHK c hP hτH hG hH hK hτK hf) :=
  secondClassification hHK c hP hG hH hK hτK hτH hX

/-- **Corollary V.6.2** (Bredon, *Introduction to Compact Transformation Groups*, Corollary V.6.2
(p. 257)). In the situation of Theorem V.6.1, with the regular bundle `ρ` fixed, let `X` be
contractible. Then `P` has a trivialization `e : N × X₁ ≅ P`, and for each `e` every map
`g : B → N ⧸ S` is the map of an `S`-reduction `f : Q → P|B₁`: `g(p_Q(q)) = n⁻¹ S` when
`f(q) = e(n, x)`. The proper `G`-spaces over `X` with regular bundle `ρ`, up to equivalence over
`X`, correspond to `[B, N ⧸ S]/π₀(N)`, homotopy classes of maps `B → N ⧸ S` modulo the translations
by `N`, which act through `π₀(N)` (`TopComb.MapClasses.smul_eq_of_joined`): for every trivialization
the class of the map of `f` goes to the class of `Y(ρ, (Q, f))`. -/
theorem corollary_V_6_2 [CompactSpace G] [T2Space P] [T2Space X] [ContractibleSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)
    (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)
    (hX : HereditarilyParacompact X) :
    (∃ e : NormalizerQuotient H × c.regular ≃ₜ P,
      (∀ n n' x, e (n * n', x) = n • e (n', x)) ∧ ∀ n x, pP (e (n, x)) = x) ∧
    (∀ e : NormalizerQuotient H × c.regular ≃ₜ P,
      (∀ n n' x, e (n * n', x) = n • e (n', x)) → (∀ n x, pP (e (n, x)) = x) →
      ∀ g : C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK),
        ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : T2Space Q)
          (_ : MulAction (normalizerInfQuotient hHK) Q) (pQ : Q → B) (f : Q → regularTop c hP),
          IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f ∧
            ∀ q, g (pQ q) = (((e.symm (f q : P)).1⁻¹ : NormalizerQuotient H) :
              NormalizerQuotient H ⧸ normalizerInfQuotient hHK)) ∧
    ∃ Ψ : RegularMapInvariants hHK B ≃ ProperSpaceClasses hHK c hP hτH,
      ∀ (e : NormalizerQuotient H × c.regular ≃ₜ P),
        (∀ n n' x, e (n * n', x) = n • e (n', x)) → (∀ n x, pP (e (n, x)) = x) →
        ∀ {Q : Type u} [TopologicalSpace Q] [T2Space Q] [MulAction (normalizerInfQuotient hHK) Q]
          {pQ : Q → B} {f : Q → regularTop c hP}
          (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
          (g : C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK)),
          (∀ q, g (pQ q) = (((e.symm (f q : P)).1⁻¹ : NormalizerQuotient H) :
            NormalizerQuotient H ⧸ normalizerInfQuotient hHK)) →
          Ψ (Quotient.mk _ (Quotient.mk _ g)) =
            Quotient.mk _ (ProperSpaceOver.ofReduction hHK c hP hτH hG hH hK hτK hf) :=
  ⟨exists_regular_trivialization c hP hX,
    fun e he hep g => exists_isReduction_of_map hHK e he hG hH hK hep g,
    secondClassification_contractible hHK c hP hG hH hK hτK hτH hX⟩

/-- **Example V.6.3, the invariant** (Bredon, *Introduction to Compact Transformation Groups*,
Example V.6.3 (p. 257)). If `N` acts on a space `Y ≅ S¹` by rotations and reflections, some
element acting by a reflection (as `N = O(2)` on `N ⧸ S = S¹` for `G = O(n)`, `K = O(n - 1)`,
`H = O(n - 2)`), then `[S¹, Y]/N ≅ ℤ₊`, by the absolute value of the degree. -/
theorem example_V_6_3_invariant {N : Type*} [Group N] {Y : Type*} [TopologicalSpace Y]
    [MulAction N Y] [ContinuousConstSMul N Y] (ψ : Y ≃ₜ Circle)
    (hN : ∀ n : N, ∃ a : Circle, (∀ y, ψ (n • y) = a * ψ y) ∨ ∀ y, ψ (n • y) = a * (ψ y)⁻¹)
    (hr : ∃ n : N, ∃ a : Circle, ∀ y, ψ (n • y) = a * (ψ y)⁻¹) :
    ∃ e : Quotient (orbitRel N (MapClasses Circle Y)) ≃ ℕ, ∀ f : C(Circle, Y),
      e (Quotient.mk _ (Quotient.mk _ f)) = (circleMapDegree ψ f).natAbs :=
  ⟨circleOrbitClassesEquiv ψ hN hr, circleOrbitDegree_mk hN⟩

/-- **Example V.6.3, first half** (Bredon, *Introduction to Compact Transformation Groups*,
Example V.6.3 (p. 257)). Let `X` be contractible with boundary `h : B ≅ S¹` (as `X = D²`), and let
`ψ : N ⧸ S ≅ S¹` be a circle on which each element of `N` acts by a rotation or a reflection, some
element by a reflection. Then the proper `G`-spaces over `X` with regular bundle `ρ`, up to
equivalence over `X`, correspond to `ℤ₊ = ℕ`, and the class of `Y(ρ, (Q, f))` goes to the absolute
value of the degree of `ψ ∘ g ∘ h⁻¹ : S¹ → S¹`, where `g : B → N ⧸ S` is the map of `f` for a
trivialization `e : N × X₁ ≅ P`, as in `corollary_V_6_2`. The case of the book, `G = O(n)`,
`K = O(n - 1)`, `H = O(n - 2)`, `X = D²`, is `example_V_6_3_orthogonal`. -/
theorem example_V_6_3 (h : B ≃ₜ Circle)
    [CompactSpace G] [T2Space P] [T2Space X] [ContractibleSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)
    (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)
    (hX : HereditarilyParacompact X)
    (ψ : NormalizerQuotient H ⧸ normalizerInfQuotient hHK ≃ₜ Circle)
    (hN : ∀ n : NormalizerQuotient H, ∃ a : Circle,
      (∀ y, ψ (n • y) = a * ψ y) ∨ ∀ y, ψ (n • y) = a * (ψ y)⁻¹)
    (hr : ∃ n : NormalizerQuotient H, ∃ a : Circle, ∀ y, ψ (n • y) = a * (ψ y)⁻¹) :
    ∃ Ψ : ProperSpaceClasses hHK c hP hτH ≃ ℕ,
      ∀ (e : NormalizerQuotient H × c.regular ≃ₜ P),
        (∀ n n' x, e (n * n', x) = n • e (n', x)) → (∀ n x, pP (e (n, x)) = x) →
        ∀ {Q : Type u} [TopologicalSpace Q] [T2Space Q] [MulAction (normalizerInfQuotient hHK) Q]
          {pQ : Q → B} {f : Q → regularTop c hP}
          (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
          (g : C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK)),
          (∀ q, g (pQ q) = (((e.symm (f q : P)).1⁻¹ : NormalizerQuotient H) :
            NormalizerQuotient H ⧸ normalizerInfQuotient hHK)) →
          Ψ (Quotient.mk _ (ProperSpaceOver.ofReduction hHK c hP hτH hG hH hK hτK hf)) =
            (circleMapDegree ψ (g.comp ⟨h.symm, h.symm.continuous⟩)).natAbs :=
  secondClassification_circle hHK c h hP hG hH hK hτK hτH hX ψ hN hr

/-- **Example V.6.3, first half, for `O(n)`-spaces over `D²`** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.6.3 (pp. 257–258)). Let `n ≥ 2`, `G = O(n)`, `K = O(n - 1)` and
`H = O(n - 2)`, the subgroups fixing `e₀` and fixing `e₀, e₁`, and let `D²` have the collar
`c(z, t) = (1 - t/4) z` (`TopComb.diskCollar`). Then `N ⧸ S ≅ S¹` by a homeomorphism `ψ` sending the
class of `A` to `(a + ib)²`, `a + ib` the coordinate of `A e₀` in the plane of `e₀, e₁`; `N` acts on
this circle by rotations and reflections, some element by a reflection; and the proper `O(n)`-spaces
over `D²` with isotropy types `O(n - 1)` over the boundary circle and `O(n - 2)` inside and with
regular bundle `ρ` correspond to `ℤ₊ = ℕ`, the class of `Y(ρ, (Q, f))` going to the absolute value
of the degree of `ψ ∘ g`, `g : S¹ → N ⧸ S` the map of `f`. -/
theorem example_V_6_3_orthogonal {n : ℕ} (hn : 2 ≤ n) :
    ∃ ψ : NormalizerQuotient (orthogonalStabilizer n 2) ⧸
        normalizerInfQuotient (orthogonalStabilizer_two_le_one hn) ≃ₜ Circle,
      (∀ A : Subgroup.normalizer (orthogonalStabilizer n 2 : Set (orthogonalGroup (Fin n) ℝ)),
        (ψ ((A : NormalizerQuotient (orthogonalStabilizer n 2)) :
          NormalizerQuotient (orthogonalStabilizer n 2) ⧸ normalizerInfQuotient _) : ℂ) =
          planeCoord hn (A : orthogonalGroup (Fin n) ℝ) ^ 2) ∧
      (∀ m : NormalizerQuotient (orthogonalStabilizer n 2), ∃ a : Circle,
        (∀ y, ψ (m • y) = a * ψ y) ∨ ∀ y, ψ (m • y) = a * (ψ y)⁻¹) ∧
      (∃ m : NormalizerQuotient (orthogonalStabilizer n 2), ∃ a : Circle,
        ∀ y, ψ (m • y) = a * (ψ y)⁻¹) ∧
      ∀ {P : Type} [TopologicalSpace P] [T2Space P]
        [MulAction (NormalizerQuotient (orthogonalStabilizer n 2)) P]
        {pP : P → diskCollar.regular}
        (hP : HasEquivariantCharts (NormalizerQuotient (orthogonalStabilizer n 2)) pP),
        ∃ Ψ : ProperSpaceClasses (orthogonalStabilizer_two_le_one hn) diskCollar hP
            diskOrbitStructure_of_forall_ne ≃ ℕ,
          ∀ (e : NormalizerQuotient (orthogonalStabilizer n 2) × diskCollar.regular ≃ₜ P),
            (∀ m m' x, e (m * m', x) = m • e (m', x)) → (∀ m x, pP (e (m, x)) = x) →
            ∀ {Q : Type} [TopologicalSpace Q] [T2Space Q]
              [MulAction (normalizerInfQuotient (orthogonalStabilizer_two_le_one hn)) Q]
              {pQ : Q → Circle} {f : Q → regularTop diskCollar hP}
              (hf : IsReduction (normalizerInfQuotient (orthogonalStabilizer_two_le_one hn)) pQ
                (regularTopProj diskCollar hP) f)
              (g : C(Circle, NormalizerQuotient (orthogonalStabilizer n 2) ⧸
                normalizerInfQuotient (orthogonalStabilizer_two_le_one hn))),
              (∀ q, g (pQ q) = (((e.symm (f q : P)).1⁻¹ :
                NormalizerQuotient (orthogonalStabilizer n 2)) :
                NormalizerQuotient (orthogonalStabilizer n 2) ⧸ normalizerInfQuotient _)) →
              Ψ (Quotient.mk _ (ProperSpaceOver.ofReduction (orthogonalStabilizer_two_le_one hn)
                  diskCollar hP diskOrbitStructure_of_forall_ne
                  (isFiniteDimRealLieGroup_orthogonalGroup n)
                  (isClosed_orthogonalStabilizer_two hn) (isClosed_orthogonalStabilizer_one hn)
                  diskOrbitStructure_onI_zero hf)) = (circleMapDegree ψ g).natAbs :=
  ⟨orthogonalCircle hn, orthogonalCircle_mk hn, orthogonalCircle_smul hn,
    exists_orthogonalCircle_smul_inv hn, fun hP => secondClassification_orthogonal hn hP⟩

end CompactTransformationGroups
