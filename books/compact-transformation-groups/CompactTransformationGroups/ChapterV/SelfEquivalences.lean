module

public import TopComb.TransformationGroups.SelfEquivalenceContractible

/-!
# Self-equivalences: Section V.7

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Theorem V.7.1 (p. 262), Proposition V.7.2 (p. 262) and Corollary V.7.3 (p. 263).

Encodings. `G` is a compact Lie group, `H ⊆ K` closed subgroups, `X` a space with a collar
`c : TopComb.BoundaryCollar B X` of its boundary `B`, `X₁ = c.regular`, `B₁ = range c.top`, and
`τ : X → OrbitType G` has value `G/K` over `B` (`hτK`) and `G/H` elsewhere (`hτH`). The regular
bundle `ρ` is a principal `N`-bundle `pP : P → X₁`, `N = N(H)/H = TopComb.NormalizerQuotient H`
(`hP`), and `(Q, f)` an `S`-reduction `f : Q → P|B₁` (`hf`), `S = [N(H) ∩ N(K)]/H =
TopComb.normalizerInfQuotient hHK`. The `G`-space `Y(ρ, (Q, f))` over `X` is
`TopComb.secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH`, with `G` acting on the balanced
products through the left factor (`TopComb.balancedProductSMulLeft`).

`π₀Γ(Map^G(ρ, ρ); S-Map^G(ξ, ξ))` is `TopComb.ReductionAutClasses pP f`: the automorphisms of the
principal bundle `P` (`N`-equivariant homeomorphisms over `X₁`) carrying `f(Q)` into itself
(`TopComb.SecondClassAut c hP f`), modulo homotopy through such automorphisms. `π₀Homeo_X^G(Y)` is
`TopComb.SpaceOver.SelfEquivalenceClasses`: the equivariant self-homeomorphisms of `Y` over `X`
modulo homotopy through these. The natural map is `TopComb.secondClassSelfEquivClasses`, induced by
`TopComb.secondClassSelfEquiv`: `[a, p] ↦ [a, φ p]` on `G/H ×_N P` and `[y, q] ↦ [y, k q]` on the
mapping cylinder part, `f ∘ k = φ ∘ f`.

For Proposition V.7.2 and Corollary V.7.3, `ρ` is trivial through `e : N × X₁ ≅ P` with
`e(n n', x) = n e(n', x)` and `pP(e(n, x)) = x`; the automorphisms of `P` are the right translations
`e(n, x) ↦ e(n g(x), x)`. Corollary V.7.3 has two forms. In
`corollary_V_7_3` the map `τ` is constant `S`: `e(1, b) ∈ f(Q)` for all `b ∈ B₁`. In
`corollary_V_7_3_contractible` `X` is contractible and the map `B → N ⧸ S` of `f` has the class of
the constant map in `[B, N ⧸ S]/π₀(N)` (`TopComb.RegularMapInvariants`). In both, `[X, B; N, S]` is
read as `[X₁, B₁; N, S]` = `TopComb.PairClasses c.regular N (range c.top) S`.

* Theorem V.7.1: `theorem_V_7_1`.
* Proposition V.7.2: `proposition_V_7_2`.
* Corollary V.7.3: `corollary_V_7_3`, `corollary_V_7_3_contractible`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction TopComb Topology TauCeti
open scoped TopComb.SecondClassification

namespace CompactTransformationGroups

attribute [local instance] balancedProductSMulLeft

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {c : BoundaryCollar B X}
  {τ : X → OrbitType G}
  {P : Type*} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  {hP : HasEquivariantCharts (NormalizerQuotient H) pP}
  {Q : Type*} [TopologicalSpace Q] [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B}
  {f : Q → regularTop c hP}

/-- **Theorem V.7.1** (p. 262). Let `G` be a compact Lie group, `H ⊆ K` closed subgroups, `X` a
hereditarily paracompact Hausdorff space with a collar of its boundary `B`, `ρ` a principal
`N(H)/H`-bundle over `X₁` and `(Q, f)` an `S`-reduction of `ρ|B₁`, `P` and `Q` Hausdorff. Then the
natural map `π₀Γ(Map^G(ρ, ρ); S-Map^G(ξ, ξ)) → π₀Homeo_X^G(Y(ρ, (Q, f)))` is bijective. -/
theorem theorem_V_7_1 (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
    (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K) [T2Space X] (hX : HereditarilyParacompact X)
    [T2Space P] [T2Space Q] :
    (∀ φ, secondClassSelfEquivClasses hHK c hP hf hτH hG hH hK hτK (Quotient.mk _ φ) =
      Quotient.mk _ (secondClassSelfEquiv hHK c hP hf hτH hG hH hK hτK φ)) ∧
    Bijective (secondClassSelfEquivClasses hHK c hP hf hτH hG hH hK hτK) :=
  ⟨fun _ => rfl, bijective_secondClassSelfEquivClasses hHK c hP hf hτH hG hH hK hτK hX⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **Proposition V.7.2** (p. 262). Let `ρ` be trivial, `e : N × X₁ ≅ P`, so that the
automorphisms of `ρ` are the right translations `e(n, x) ↦ e(n g(x), x)` by maps `g : X₁ → N`, and
let `τ(b) = S n` at `b ∈ B₁`, that is, `e(n, b) ∈ f(Q)`. Then the fibre at `b` of the
`S`-subbundle `S-Map^G(ξ, ξ)`, the set of `m ∈ N` whose right translation carries `f(Q)` over `b`
into itself, is `τ(b)⁻¹ S τ(b) = n⁻¹ S n`. -/
theorem proposition_V_7_2 (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
    (e : NormalizerQuotient H × c.regular ≃ₜ P)
    (he : ∀ n n' x, e (n * n', x) = n • e (n', x)) (hep : ∀ n x, pP (e (n, x)) = x)
    {b : B} {n : NormalizerQuotient H} (hn : e (n, c.top b) ∈ range fun q => (f q : P))
    (m : NormalizerQuotient H) :
    (∀ q, pQ q = b → ∃ q', e ((e.symm (f q)).1 * m, c.top b) = f q') ↔
      ∃ s ∈ normalizerInfQuotient hHK, m = n⁻¹ * s * n :=
  preserves_reduction_iff hHK c hP hf e he hep hn m

/-- **Corollary V.7.3 for constant `τ`** (p. 263). Let `G` be a compact Lie group, `H ⊆ K` closed
subgroups, `X` a hereditarily paracompact Hausdorff space with a collar of its boundary `B`, `ρ`
trivial, `e : N × X₁ ≅ P`, and `τ` constant: `e(1, b) ∈ f(Q)` for all `b ∈ B₁`. Then, for `P` and
`Q` Hausdorff, `g ↦ [e(n, x) ↦ e(n g(x), x)]` induces a bijection
`[X₁, B₁; N, S] ≅ π₀Homeo_X^G(Y(ρ, (Q, f)))`. -/
theorem corollary_V_7_3 (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
    (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K) [T2Space X] (hX : HereditarilyParacompact X)
    [T2Space P] [T2Space Q] (e : NormalizerQuotient H × c.regular ≃ₜ P)
    (he : ∀ n n' x, e (n * n', x) = n • e (n', x)) (hep : ∀ n x, pP (e (n, x)) = x)
    (hef : ∀ b, e (1, c.top b) ∈ range fun q => (f q : P)) :
    ∃ F : PairClasses c.regular (NormalizerQuotient H) (range c.top)
        (normalizerInfQuotient hHK : Set (NormalizerQuotient H)) ≃
      SpaceOver.SelfEquivalenceClasses (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH),
      ∀ g, F (Quotient.mk _ g) = Quotient.mk _ (secondClassSelfEquiv hHK c hP hf hτH hG hH hK hτK
        (pairSecondClassAut hHK c hP hf e he hep hef g)) :=
  exists_pairClasses_equiv_selfEquivalenceClasses hHK c hP hf e he hep hτH hG hH hK hτK hX hef

section Contractible

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type u} [TopologicalSpace B] [TopologicalSpace X] {c : BoundaryCollar B X}
  {τ : X → OrbitType G}
  {P : Type u} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  {hP : HasEquivariantCharts (NormalizerQuotient H) pP}

/-- **Corollary V.7.3** (p. 263). Let `G` be a compact Lie group, `H ⊆ K` closed subgroups, `X` a
contractible, hereditarily paracompact Hausdorff space with a collar of its boundary `B`, and
`(Q, f)` an `S`-reduction of `ρ|B₁` whose map `g : B → N ⧸ S`, for a trivialization
`e : N × X₁ ≅ P`, has the class of the constant map in `[B, N ⧸ S]/π₀(N)`. Then
`[X₁, B₁; N, S] ≅ π₀Homeo_X^G(Y(ρ, (Q, f)))`. The bijection is as follows: there are an
`S`-reduction `f'` with constant `τ`, `e(1, b) ∈ f'(Q')` for `b ∈ B₁`, and an equivalence
`θ : Y(ρ, (Q', f')) ≅ Y(ρ, (Q, f))` over `X`, and the class of `k` goes to the class of
`θ φ_k θ⁻¹`, `φ_k` the self-equivalence of `Y(ρ, (Q', f'))` with `e(n, x) ↦ e(n k(x), x)`. -/
theorem corollary_V_7_3_contractible {Q : Type u} [TopologicalSpace Q] [T2Space Q]
    [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B} {f : Q → regularTop c hP}
    (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
    (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K) [T2Space X] [ContractibleSpace X]
    (hX : HereditarilyParacompact X) [T2Space P] (e : NormalizerQuotient H × c.regular ≃ₜ P)
    (he : ∀ n n' x, e (n * n', x) = n • e (n', x)) (hep : ∀ n x, pP (e (n, x)) = x)
    {g : C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK)}
    (hg : ∀ q, g (pQ q) = (((e.symm (f q : P)).1⁻¹ : NormalizerQuotient H) :
      NormalizerQuotient H ⧸ normalizerInfQuotient hHK))
    (htriv : (Quotient.mk _ (Quotient.mk _ g) : RegularMapInvariants hHK B) =
      Quotient.mk _ (Quotient.mk _ (constantCosetMap hHK B))) :
    ∃ (Q' : Type u) (_ : TopologicalSpace Q') (_ : T2Space Q')
      (_ : MulAction (normalizerInfQuotient hHK) Q') (pQ' : Q' → B) (f' : Q' → regularTop c hP)
      (hf' : IsReduction (normalizerInfQuotient hHK) pQ' (regularTopProj c hP) f')
      (hef : ∀ b, e (1, c.top b) ∈ range fun q => (f' q : P))
      (θ : EquivariantHomeomorph G (secondClassSpace hHK c hP hf' hτH)
        (secondClassSpace hHK c hP hf hτH))
      (hθ : ∀ w, (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj (θ w) =
        (secondClassSpaceOver hHK c hP hf' hG hH hK hτK hτH).proj w)
      (F : PairClasses c.regular (NormalizerQuotient H) (range c.top)
          (normalizerInfQuotient hHK : Set (NormalizerQuotient H)) ≃
        SpaceOver.SelfEquivalenceClasses (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH)),
      ∀ k, F (Quotient.mk _ k) = Quotient.mk _ (SpaceOver.selfEquivalenceConj θ hθ
        (secondClassSelfEquiv hHK c hP hf' hτH hG hH hK hτK
          (pairSecondClassAut hHK c hP hf' e he hep hef k))) :=
  exists_pairClasses_equiv_selfEquivalenceClasses_of_contractible hHK c hP hG hH hK hτK hτH e he
    hep hX hf hg htriv

end Contractible

end CompactTransformationGroups
