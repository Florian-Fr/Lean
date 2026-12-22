module

public import TopComb.TransformationGroups.ReductionHomotopy
public import TopComb.TransformationGroups.ReductionHomotopyEquivalence
public import TopComb.TransformationGroups.ReductionHomotopyCosets

/-!
# Chapter V, Section 3: Theorem V.3.3 and the converse half of the remark after Theorem V.3.1

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Section V.3 (pp. 235–237): the second half of the remark after Theorem V.3.1 and
Theorem V.3.3.

Encodings as in `ChapterV/Reductions.lean`: principal bundles are actions with
`TopComb.HasEquivariantCharts`, `S\T` is read as `T ⧸ S`, "`T → S\T` is a bundle" is the existence
of local cross sections of `T → T ⧸ S`, `S`-reductions are `TopComb.IsReduction`, their cross
sections `TopComb.IsReduction.reductionSection`, and T- and S-equivalences
`TopComb.IsGroupEquivalence` with `L = ⊤` and `L = S`.

Readings of Theorem V.3.3. The book assumes that `S ↪ T` is a weak homotopy equivalence and that
`B` is paracompact and of the homotopy type of a CW complex; the proof is obstruction theory.
Here `B` is paracompact Hausdorff, with no CW hypothesis, and the hypothesis on `S ↪ T` is read
for (a) as "`T ⧸ S` is contractible" and for (b) as "`S ↪ T` is a homotopy equivalence"; the
proofs use Dold's theorem on numerable bundles (T. tom Dieck, *Transformation Groups*, I (8.16)).
In Chapter V the theorem is applied with `S` a strong deformation retract of `T` (Lemma V.4.1).
"`F` is an `S`-equivariant homotopy of reductions" is an `S`-equivariant map `F : X × I → Y` with
`p_Y (F (x, t)) = p_X x`. In (b), "`φ` is homotopic through T-equivalences to `φ'`" is a family
of maps `Φ_u : A ×_S X → A ×_S X'` over `B` (`u ∈ I`), continuous as a map
`(A ×_S X) × I → A ×_S X'`, with `Φ_0 = φ`, `Φ_1 = φ'` and every `Φ_u` a T-equivalence; `A` is a
`T`-space such that `t ↦ (a ↦ t a)` is an embedding `T → C(A, A)` (`TopComb.actionMap`), as in
`ChapterV/Reductions.lean`.

Results:

* Remark after Theorem V.3.1, second part: `remark_V_3_1_converse`.
* Theorem V.3.3(a): `theorem_V_3_3_a`; with the hypothesis "`S ↪ T` is a homotopy equivalence"
  for a paracompact Hausdorff coset space `T ⧸ S`: `theorem_V_3_3_a_of_homotopyEquiv`.
* Theorem V.3.3(b): `theorem_V_3_3_b`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti TopComb

namespace CompactTransformationGroups

/-- **Remark after Theorem V.3.1**, second part (p. 235). Let `T → S\T` be a bundle (local cross
sections of `T → T ⧸ S`), `Y → B` a principal `T`-bundle over a paracompact space `B`, and
`f : X → Y` an `S`-reduction. Every homotopy `H : B × I → (S\T) ×_T Y` of cross sections starting
at the cross section `σ_f` of `f` is induced by an `S`-equivariant homotopy `F : X × I → Y` of `f`
over `B`: `H (p_X x, t) = [eS, F (x, t)]`. -/
theorem remark_V_3_1_converse {T Y B X : Type*} [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] [T2Space T] {S : Subgroup T} [TopologicalSpace Y] [T2Space Y]
    [MulAction T Y] [TopologicalSpace B] [T2Space B] [ParacompactSpace B] [TopologicalSpace X]
    [T2Space X] [MulAction S X] {pX : X → B} {pY : Y → B} {f : X → Y}
    (hY : HasEquivariantCharts T pY)
    (hsec : ∀ q : T ⧸ S, ∃ U : Set (T ⧸ S), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → T, Continuous τ ∧ ∀ u, (τ u : T ⧸ S) = u)
    (hf : IsReduction S pX pY f) (H : C(B × unitInterval, BalancedProduct T (T ⧸ S) Y))
    (hH0 : ∀ b, H (b, 0) = hf.reductionSection b)
    (hHp : ∀ b t, balancedProj T (T ⧸ S) pY (H (b, t)) = b) :
    ∃ F : C(X × unitInterval, Y), (∀ x, F (x, 0) = f x) ∧
      (∀ (s : S) x t, F (s • x, t) = (s : T) • F (x, t)) ∧ (∀ x t, pY (F (x, t)) = pX x) ∧
      ∀ x t, H (pX x, t) = BalancedProduct.mk T ((1 : T) : T ⧸ S) (F (x, t)) :=
  exists_equivariantHomotopy_of_sectionHomotopy hY hsec hf H hH0 hHp

/-- **Theorem V.3.3(a)** (p. 237). Let `T` be a topological group and `S` a closed subgroup such
that `T → S\T` is a bundle (local cross sections of `T → T ⧸ S`) and `T ⧸ S` is contractible, and
let `B` be paracompact. Then every principal `T`-bundle `Y → B` has an `S`-reduction (the
inclusion `σ^* Y → Y` for a cross section `σ` of `(S\T) ×_T Y → B`), and any two `S`-reductions
`f : X → Y`, `f' : X' → Y` are `S`-equivariantly homotopic to equivalent `S`-reductions: there is
an `S`-equivariant homotopy `F : X × I → Y` over `B` from `f` to a reduction `F_1` equivalent to
`f'`. -/
theorem theorem_V_3_3_a {T Y B X X' : Type*} [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] [T2Space T] {S : Subgroup T} (_hS : IsClosed (S : Set T))
    (hsec : ∀ q : T ⧸ S, ∃ U : Set (T ⧸ S), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → T, Continuous τ ∧ ∀ u, (τ u : T ⧸ S) = u)
    [ContractibleSpace (T ⧸ S)] [TopologicalSpace Y] [T2Space Y] [MulAction T Y]
    [TopologicalSpace B] [T2Space B] [ParacompactSpace B] [TopologicalSpace X] [T2Space X]
    [MulAction S X] [TopologicalSpace X'] [T2Space X'] [MulAction S X'] {pY : Y → B}
    (hY : HasEquivariantCharts T pY) :
    (∃ σ : C(B, BalancedProduct T (T ⧸ S) Y), (∀ b, balancedProj T (T ⧸ S) pY (σ b) = b) ∧
      IsReduction S (fun y : sectionSubMulAction S hY σ => pY y) pY
        (fun y : sectionSubMulAction S hY σ => (y : Y))) ∧
    ∀ {pX : X → B} {pX' : X' → B} {f : X → Y} {f' : X' → Y} (_hf : IsReduction S pX pY f)
      (_hf' : IsReduction S pX' pY f'),
      ∃ F : C(X × unitInterval, Y), (∀ x, F (x, 0) = f x) ∧
        (∀ (s : S) x t, F (s • x, t) = (s : T) • F (x, t)) ∧ (∀ x t, pY (F (x, t)) = pX x) ∧
        AreEquivalentReductions S (fun x => F (x, 1)) f' :=
  ⟨exists_reduction_of_contractible hY hsec,
    fun hf hf' => exists_homotopy_areEquivalentReductions hY hsec hf hf'⟩

/-- **Theorem V.3.3(a)** with a homotopy equivalence `S ↪ T` (p. 237). Let `T` be a topological
group and `S` a closed subgroup such that `T → S\T` is a bundle (local cross sections of
`T → T ⧸ S`), the inclusion `S ↪ T` is a homotopy equivalence and `T ⧸ S` is paracompact
Hausdorff (for instance a Lie group `T`), and let `B` be paracompact. Then `T ⧸ S` is contractible
(`TopComb.contractibleSpace_of_homotopyEquiv`), and the conclusions of `theorem_V_3_3_a` hold:
every principal `T`-bundle `Y → B` has an `S`-reduction, and any two `S`-reductions are
`S`-equivariantly homotopic to equivalent `S`-reductions. -/
theorem theorem_V_3_3_a_of_homotopyEquiv {T Y B X X' : Type*} [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] [T2Space T] {S : Subgroup T} (hS : IsClosed (S : Set T))
    (hsec : ∀ q : T ⧸ S, ∃ U : Set (T ⧸ S), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → T, Continuous τ ∧ ∀ u, (τ u : T ⧸ S) = u)
    (hST : ∃ e : ContinuousMap.HomotopyEquiv S T, ∀ s, e s = (s : T))
    [T2Space (T ⧸ S)] [ParacompactSpace (T ⧸ S)] [TopologicalSpace Y] [T2Space Y]
    [MulAction T Y] [TopologicalSpace B] [T2Space B] [ParacompactSpace B] [TopologicalSpace X]
    [T2Space X] [MulAction S X] [TopologicalSpace X'] [T2Space X'] [MulAction S X'] {pY : Y → B}
    (hY : HasEquivariantCharts T pY) :
    ContractibleSpace (T ⧸ S) ∧
    (∃ σ : C(B, BalancedProduct T (T ⧸ S) Y), (∀ b, balancedProj T (T ⧸ S) pY (σ b) = b) ∧
      IsReduction S (fun y : sectionSubMulAction S hY σ => pY y) pY
        (fun y : sectionSubMulAction S hY σ => (y : Y))) ∧
    ∀ {pX : X → B} {pX' : X' → B} {f : X → Y} {f' : X' → Y} (_hf : IsReduction S pX pY f)
      (_hf' : IsReduction S pX' pY f'),
      ∃ F : C(X × unitInterval, Y), (∀ x, F (x, 0) = f x) ∧
        (∀ (s : S) x t, F (s • x, t) = (s : T) • F (x, t)) ∧ (∀ x t, pY (F (x, t)) = pX x) ∧
        AreEquivalentReductions S (fun x => F (x, 1)) f' := by
  obtain ⟨e, he⟩ := hST
  have := contractibleSpace_of_homotopyEquiv hsec e he
  exact ⟨this, theorem_V_3_3_a (X := X) (X' := X') hS hsec hY⟩

/-- **Theorem V.3.3(b)** (p. 237). Let `T` be a topological group and `S` a closed subgroup such
that the inclusion `S ↪ T` is a homotopy equivalence, and let `B` be paracompact. Let `A` be a
locally compact `T`-space with `T ⊆ Map(A, A)` carrying the compact-open topology, and `X, X'`
principal `S`-bundles over `B`. Then every T-equivalence `φ : A ×_S X → A ×_S X'` is homotopic
through T-equivalences to an S-equivalence: there are maps `Φ_u : A ×_S X → A ×_S X'` over `B`,
continuous in `([a, x], u)`, with `Φ_0 = φ`, every `Φ_u` a T-equivalence, and `Φ_1` an
S-equivalence. -/
theorem theorem_V_3_3_b {T A X X' B : Type*} [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] [T2Space T] {S : Subgroup T} (_hS : IsClosed (S : Set T))
    (hST : ∃ e : ContinuousMap.HomotopyEquiv S T, ∀ s, e s = (s : T))
    [TopologicalSpace A] [T2Space A] [LocallyCompactSpace A] [MulAction T A]
    [ContinuousSMul T A] (hT : IsEmbedding (actionMap (T := T) A))
    [TopologicalSpace X] [T2Space X] [MulAction S X] [TopologicalSpace X'] [T2Space X']
    [MulAction S X'] [TopologicalSpace B] [T2Space B] [ParacompactSpace B] {pX : X → B}
    {pX' : X' → B} (hX : HasEquivariantCharts S pX) (hX' : HasEquivariantCharts S pX')
    (φ : {φ : C(BalancedProduct S A X, BalancedProduct S A X') //
      ∀ z, balancedProj S A pX' (φ z) = balancedProj S A pX z})
    (hφ : IsGroupEquivalence hX hX' ⊤ φ) :
    ∃ Φ : unitInterval → {φ : C(BalancedProduct S A X, BalancedProduct S A X') //
        ∀ z, balancedProj S A pX' (φ z) = balancedProj S A pX z},
      Continuous (fun w : BalancedProduct S A X × unitInterval => (Φ w.2).1 w.1) ∧ Φ 0 = φ ∧
      (∀ u, IsGroupEquivalence hX hX' ⊤ (Φ u)) ∧ IsGroupEquivalence hX hX' S (Φ 1) := by
  obtain ⟨e, he⟩ := hST
  exact exists_homotopy_isGroupEquivalence hX hX' hT e he φ hφ

end CompactTransformationGroups
