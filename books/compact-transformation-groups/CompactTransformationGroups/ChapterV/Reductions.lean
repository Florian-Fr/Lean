module

public import TopComb.TransformationGroups.StructureReductionCosetMaps
public import TopComb.TransformationGroups.StructureReductionEquivalence
public import TopComb.TransformationGroups.StructureReductionHomogeneous

/-!
# Chapter V, Sections 3 and 4: reductions of the structure group and maps of homogeneous spaces

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Section V.3 (pp. 233–237: Theorems V.3.1 and V.3.2, the notes before Theorem V.3.1, the
remark after it, and T- and S-equivalences with the remark on them) and Proposition V.4.3 with
the remark after it (pp. 245–246).

Encodings. Groups and spaces are Hausdorff, as everywhere in the book, and "map" means continuous
map. Principal bundles and associated bundles are encoded as in `ChapterIIBundles.lean`: a
principal `K`-bundle `p : X → B` is an action of `K` on `X` with
`TopComb.HasEquivariantCharts K p`, and `F ×_K X` is `TauCeti.BalancedProduct K F X` with
projection `TopComb.balancedProj K F p`. The book's right actions are read as left actions through
inverses. In particular the space `S\T` of right cosets of a subgroup `S ⊆ T`, with its right
action of `T`, is read as the space `T ⧸ S` of left cosets with the left action of `T`
(`S t ↦ t⁻¹ S`); the associated bundle `(S\T) ×_T Y` is `BalancedProduct T (T ⧸ S) Y`, and the
hypothesis "`T → S\T` is a bundle" of Theorem V.3.1 is the existence of local cross sections of
`T → T ⧸ S` (equivalent to it for a closed subgroup `S`, by `TopComb.isPrincipalBundle_cosetCharts`
and the charts `u ↦ φ(e, u)`).

* An `S`-reduction `f : X → Y` of the principal `T`-bundle `p_Y : Y → B` to the principal
  `S`-bundle `p_X : X → B` is `TopComb.IsReduction S p_X p_Y f`: `p_X` has equivariant charts for
  the action of `S`, and `f` is an `S`-equivariant map over `B`. Two reductions `f, f'` are
  equivalent, `TopComb.AreEquivalentReductions S f f'`, if `f' ∘ φ = f` for an `S`-equivariant
  map `φ : X → X'`. The cross section `σ_f : B → (S\T) ×_T Y` of a reduction is
  `TopComb.IsReduction.reductionSection`, with `σ_f (p_X x) = [eS, f x]`. For a cross section
  `σ`, the reduction `σ^* Y → Y` of the book is the inclusion of the `S`-invariant subspace
  `TopComb.sectionSubMulAction S hY σ = {y | σ (p_Y y) = [eS, y]}` of `Y`.
* In Theorem V.3.2, `T = N(H)/H` is `TopComb.NormalizerQuotient H`, acting on `G/H` by right
  translation (read as a left action through inverses), and `G` acts on `(G/H) ×_S X` by
  `g [q, x] = [g q, x]` (`TopComb.balancedProductSMulLeft`).
* For T- and S-equivalences, `A` is a left `T`-space (the book's effective right `T`-space) such
  that `t ↦ (a ↦ t a)` is an embedding `T → C(A, A)` with the compact-open topology
  (`TopComb.actionMap`): `T` is a subgroup of `Map(A, A)` with the compact-open topology. A map
  `φ : A ×_S X → A ×_S X'` over `B` is an `L`-equivalence, `TopComb.IsGroupEquivalence hX hX' L φ`,
  if the family `Φ : X ×_B X' → Map(A, A)` of Theorem II.2.7 with `φ[a, x] = [Φ(x, x')(a), x']`
  takes values in the maps `a ↦ t a` with `t ∈ L`; the book's T-equivalences are the case
  `L = ⊤` and its S-equivalences the case `L = S`.
* In Proposition V.4.3, equivariant maps `φ, ψ : X → Y` are equivalent,
  `TopComb.AreEquivalentMaps φ ψ`, if `ψ ∘ α = β ∘ φ` for equivariant homeomorphisms
  `α : X → X` and `β : Y → Y`. The fixed set `(G/K)^H` is `TopComb.fixedPointsNormalizer H K`,
  and a compact Lie group is a group with `LieGroup I ∞ G` and `CompactSpace G`. The orbit of
  `gK ∈ (G/K)^H` under `N(H)/H × N(K)/K` is written with representatives in `N(H)` and `N(K)`:
  the points `a g b K`. A pair `(H', K')` is attached to `φ : G/H → G/K` as the pair
  `(H, G_{φ(eH)})` of `H` and the isotropy group of `φ(eH)`, and conjugation by `c` is
  `Subgroup.map (MulAut.conj c).toMonoidHom`.

Results:

* Notes before Theorem V.3.1: `remark_V_3_equivalence_homeomorph`, `remark_V_3_orbit_space`,
  `remark_V_3_cosets` (for `S` a compact Lie group).
* Theorem V.3.1: `theorem_V_3_1`.
* Remark after Theorem V.3.1, first part (an equivariant homotopy over `B` of reductions induces a
  homotopy of cross sections): `remark_V_3_1`. The converse (every homotopy of cross sections
  comes from an equivariant homotopy, for paracompact `B`) is `remark_V_3_1_converse` in
  `ChapterV/ReductionHomotopy.lean`.
* Theorem V.3.2: `theorem_V_3_2`.
* Remark on T- and S-equivalences (pp. 236–237): `remark_V_3_2_T_equivalence`,
  `remark_V_3_2_S_equivalence`, `remark_V_3_2_inverse`.
* Proposition V.4.3: `proposition_V_4_3` (the maps and `(G/K)^H`, the orbits of
  `N(H)/H × N(K)/K`), `proposition_V_4_3_pairs` (simultaneous conjugacy classes of pairs),
  `proposition_V_4_3_unique` (`H ⊆ K`: one class iff `(G/K)^H = N(H) N(K) / K`),
  `proposition_V_4_3_transitive` and `proposition_V_4_3_connected` (the last sentence).
* Remark after Proposition V.4.3 (p. 246): `remark_V_4_3`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti TopComb Manifold

open scoped ContDiff

attribute [local instance] balancedProductSMulLeft

namespace CompactTransformationGroups

/-! ## Section V.3: reductions of the structure group -/

/-- **Equivalences of reductions are homeomorphisms** (Section V.3, p. 234). If `f : X → Y` and
`f' : X' → Y` are `S`-reductions and `φ : X → X'` is an `S`-equivariant map with `f' ∘ φ = f`,
then `φ` is a homeomorphism. -/
theorem remark_V_3_equivalence_homeomorph {T X X' Y B : Type*} [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] [T2Space T] {S : Subgroup T} [TopologicalSpace X] [T2Space X]
    [MulAction S X] [TopologicalSpace X'] [T2Space X'] [MulAction S X'] [TopologicalSpace Y]
    [T2Space Y] [MulAction T Y] [TopologicalSpace B] [T2Space B] {pX : X → B} {pX' : X' → B}
    {pY : Y → B}
    {f : X → Y} {f' : X' → Y} (hf : IsReduction S pX pY f) (hf' : IsReduction S pX' pY f')
    (φ : C(X, X')) (hφ : ∀ (s : S) (x : X), φ (s • x) = s • φ x)
    (hφf : ∀ x, f' (φ x) = f x) : IsHomeomorph φ :=
  isHomeomorph_of_areEquivalentReductions hf hf' φ hφ hφf

/-- **The orbit space `S\Y`** (Section V.3, p. 234). For a subgroup `S` of `T` and a `T`-space
`Y`, the map `S y ↦ [eS, y]` is a homeomorphism `S\Y ≅ (S\T) ×_T Y`. -/
theorem remark_V_3_orbit_space {T Y : Type*} [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] [T2Space T] (S : Subgroup T) [TopologicalSpace Y] [T2Space Y]
    [MulAction T Y] [ContinuousSMul T Y] :
    ∃ e : orbitRel.Quotient S Y ≃ₜ BalancedProduct T (T ⧸ S) Y,
      ∀ y, e (Quotient.mk _ y) = BalancedProduct.mk T ((1 : T) : T ⧸ S) y :=
  ⟨orbitBalancedHomeomorph S, orbitBalancedHomeomorph_mk S⟩

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)

include I

/-- **Note before Theorem V.3.1** (p. 234, with Theorem II.5.8). If a subgroup `S` of `T` is a
compact Lie group, then `T → S\T` is a principal `S`-bundle: the orbit map of the action of `S`
on `T` by left translation has equivariant charts. In particular `T → T ⧸ S` has local cross
sections, the hypothesis of Theorem V.3.1. -/
theorem remark_V_3_cosets {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [T2Space T] {S : Subgroup T} [ChartedSpace M S] [LieGroup I ∞ S] [CompactSpace S] :
    HasEquivariantCharts S (Quotient.mk (orbitRel S T)) ∧
      ∀ q : T ⧸ S, ∃ U : Set (T ⧸ S), IsOpen U ∧ q ∈ U ∧
        ∃ τ : U → T, Continuous τ ∧ ∀ u, (τ u : T ⧸ S) = u := by
  have : CompletelyRegularSpace T :=
    @UniformSpace.toCompletelyRegularSpace T (IsTopologicalGroup.rightUniformSpace T)
  exact ⟨hasEquivariantCharts_of_lieGroup I fun s t h =>
      Subtype.ext (mul_right_cancel (h.trans (one_mul t).symm)),
    exists_localSection_coset_of_lieGroup_subgroup I⟩

end Lie

/-- **Theorem V.3.1** (p. 234). Let `S` be a subgroup of `T` such that `T → S\T` is a bundle
(`T → T ⧸ S` has local cross sections), and let `Y → B` be a principal `T`-bundle. The
assignment `f ↦ σ_f`, `σ_f (p_X x) = [eS, f x]`, of the cross section of `(S\T) ×_T Y → B` to an
`S`-reduction `f : X → Y` is a one-one correspondence between equivalence classes of
`S`-reductions of `Y` and cross sections of `(S\T) ×_T Y → B`: every cross section `σ` is the
cross section of the reduction `σ^* Y → Y`, and two reductions have the same cross section
exactly when they are equivalent. -/
theorem theorem_V_3_1 {T Y B X X' : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [T2Space T] {S : Subgroup T} [TopologicalSpace Y] [T2Space Y] [MulAction T Y]
    [TopologicalSpace B] [T2Space B] [TopologicalSpace X] [T2Space X] [MulAction S X]
    [TopologicalSpace X'] [T2Space X'] [MulAction S X'] {pY : Y → B}
    (hY : HasEquivariantCharts T pY)
    (hsec : ∀ q : T ⧸ S, ∃ U : Set (T ⧸ S), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → T, Continuous τ ∧ ∀ u, (τ u : T ⧸ S) = u) :
    (∀ {pX : X → B} {f : X → Y} (hf : IsReduction S pX pY f) (x : X),
      hf.reductionSection (pX x) = BalancedProduct.mk T ((1 : T) : T ⧸ S) (f x)) ∧
    (∀ σ : C(B, BalancedProduct T (T ⧸ S) Y), (∀ b, balancedProj T (T ⧸ S) pY (σ b) = b) →
      ∃ hf : IsReduction S (fun y : sectionSubMulAction S hY σ => pY y) pY
        (fun y : sectionSubMulAction S hY σ => (y : Y)), hf.reductionSection = σ) ∧
    ∀ {pX : X → B} {pX' : X' → B} {f : X → Y} {f' : X' → Y} (hf : IsReduction S pX pY f)
      (hf' : IsReduction S pX' pY f'),
      hf.reductionSection = hf'.reductionSection ↔ AreEquivalentReductions S f f' :=
  ⟨fun hf x => hf.reductionSection_apply x,
    fun σ hσ => exists_isReduction_reductionSection_eq hY hsec σ hσ,
    fun hf hf' => reductionSection_eq_iff hY hsec hf hf'⟩

/-- **Remark after Theorem V.3.1**, first part (p. 235). If `f : X → Y` is an `S`-reduction and
`F : X × I → Y` is an `S`-equivariant homotopy over `B`, then `F` induces a homotopy
`H : B × I → (S\T) ×_T Y` of cross sections, `H (p_X x, t) = [eS, F (x, t)]`. -/
theorem remark_V_3_1 {T Y B X : Type*} [Group T] [TopologicalSpace T] [T2Space T]
    {S : Subgroup T} [TopologicalSpace Y] [T2Space Y] [MulAction T Y] [TopologicalSpace B]
    [T2Space B] [TopologicalSpace X] [T2Space X] [MulAction S X] {pX : X → B} {pY : Y → B}
    (hY : HasEquivariantCharts T pY) (hX : HasEquivariantCharts S pX)
    (F : C(X × unitInterval, Y)) (hF : ∀ (s : S) x t, F (s • x, t) = (s : T) • F (x, t))
    (hFp : ∀ x t, pY (F (x, t)) = pX x) :
    ∃ H : C(B × unitInterval, BalancedProduct T (T ⧸ S) Y),
      (∀ x t, H (pX x, t) = BalancedProduct.mk T ((1 : T) : T ⧸ S) (F (x, t))) ∧
        ∀ b t, balancedProj T (T ⧸ S) pY (H (b, t)) = b := by
  obtain ⟨H, hH⟩ := exists_homotopy_reductionSection hX F hF
  refine ⟨H, hH, fun b t => ?_⟩
  obtain ⟨x, rfl⟩ := hX.surjective b
  rw [hH, hY.proj_balancedProj_mk, hFp]

/-- **Theorem V.3.2** (p. 236). Let `G` be a compact group, `H ⊆ G` a closed subgroup,
`T = N(H)/H` and `S ⊆ T` a closed subgroup, and let `X → B` and `Y → B` be principal `S`- and
`T`-bundles. To each reduction `f : X → Y` of `Y` to `X` is associated the `G`-equivariant map
`f' : (G/H) ×_S X → (G/H) ×_T Y` over `B`, `f'[gH, x] = [gH, f(x)]`, and this is a one-one
correspondence of `S`-reductions of `Y` to `X` and `G`-equivariant maps over `B` of the
associated `G/H`-bundles: a map `F` is a `G`-equivariant map over `B` exactly when `F = f'` for
a unique reduction `f`. -/
theorem theorem_V_3_2 {G X Y B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] {H : Subgroup G} (hH : IsClosed (H : Set G))
    {S : Subgroup (NormalizerQuotient H)} (_hS : IsClosed (S : Set (NormalizerQuotient H)))
    [TopologicalSpace X] [T2Space X] [MulAction S X] [TopologicalSpace Y] [T2Space Y]
    [MulAction (NormalizerQuotient H) Y] [TopologicalSpace B] [T2Space B] {pX : X → B}
    {pY : Y → B} (hX : HasEquivariantCharts S pX)
    (hY : HasEquivariantCharts (NormalizerQuotient H) pY)
    (F : C(BalancedProduct S (G ⧸ H) X, BalancedProduct (NormalizerQuotient H) (G ⧸ H) Y)) :
    ((∀ z, balancedProj _ (G ⧸ H) pY (F z) = balancedProj S (G ⧸ H) pX z) ∧
        ∀ (g : G) z, F (g • z) = g • F z) ↔
      ∃! f : C(X, Y), IsReduction S pX pY f ∧
        ∀ q x, F (BalancedProduct.mk S q x) = BalancedProduct.mk _ q (f x) := by
  have hbij := bijective_reductionExtension hH hY hX
  constructor
  · rintro ⟨hFp, hFG⟩
    obtain ⟨⟨f, hf⟩, hfF⟩ := hbij.2 ⟨F, hFp, hFG⟩
    have hval : reductionExtension f hf.map_smul = F := congrArg Subtype.val hfF
    refine ⟨f, ⟨hf, fun q x => ?_⟩, fun f₁ ⟨hf₁, hf₁F⟩ => ?_⟩
    · rw [← hval]
      rfl
    · have h := hbij.1 (a₁ := ⟨f₁, hf₁⟩) (a₂ := ⟨f, hf⟩)
        (Subtype.ext (ContinuousMap.ext fun z => ?_))
      · exact congrArg Subtype.val h
      · obtain ⟨⟨q, x⟩, rfl⟩ := Quotient.exists_rep z
        show reductionExtension f₁ hf₁.map_smul (BalancedProduct.mk S q x) =
          reductionExtension f hf.map_smul (BalancedProduct.mk S q x)
        rw [reductionExtension_mk, reductionExtension_mk, ← hf₁F, ← hval]
        rfl
  · rintro ⟨f, ⟨hf, hfF⟩, -⟩
    have hF : F = reductionExtension f hf.map_smul := ContinuousMap.ext fun z => by
      obtain ⟨⟨q, x⟩, rfl⟩ := Quotient.exists_rep z
      exact hfF q x
    subst hF
    exact ⟨balancedProj_reductionExtension hX hY f hf.map_smul hf.proj_apply,
      reductionExtension_smul f hf.map_smul⟩

/-! ### T- and S-equivalences -/

section Equivalences

variable {T A X X' B : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
  {S : Subgroup T} [TopologicalSpace A] [MulAction T A] [ContinuousSMul T A]
  [TopologicalSpace X] [MulAction S X] [TopologicalSpace X'] [MulAction S X'] [TopologicalSpace B]
  {pX : X → B} {pX' : X' → B}

/-- **Remark on T-equivalences** (pp. 236–237). Let `T ⊆ Map(A, A)` carry the compact-open
topology and let `X, X'` be principal `S`-bundles over `B`. A map `φ : A ×_S X → A ×_S X'` over
`B` is a T-equivalence exactly when it is induced from a map `ψ : T ×_S X → T ×_S X'` over `B`
which is equivariant for the right action `[t, x] t' = [t t', x]` of `T`: through
`A ×_S X = A ×_T (T ×_S X)`, `ψ[e, x] = [t, x']` gives `φ[a, x] = [t a, x']`. -/
theorem remark_V_3_2_T_equivalence [T2Space T] [T2Space A] [T2Space X] [T2Space X'] [T2Space B]
    (hX : HasEquivariantCharts S pX)
    (hX' : HasEquivariantCharts S pX') (hT : IsEmbedding (actionMap (T := T) A))
    (φ : {φ : C(BalancedProduct S A X, BalancedProduct S A X') //
      ∀ z, balancedProj S A pX' (φ z) = balancedProj S A pX z}) :
    IsGroupEquivalence hX hX' ⊤ φ ↔
      ∃ ψ : C(BalancedProduct S T X, BalancedProduct S T X'),
        (∀ z, balancedProj S T pX' (ψ z) = balancedProj S T pX z) ∧
        (∀ t z, ψ (balancedRightMul S X t z) = balancedRightMul S X' t (ψ z)) ∧
        ∀ a x t x', ψ (BalancedProduct.mk S 1 x) = BalancedProduct.mk S t x' →
          φ.1 (BalancedProduct.mk S a x) = BalancedProduct.mk S (t • a) x' :=
  isGroupEquivalence_top_iff hX hX' hT φ

/-- **Remark on S-equivalences** (p. 237). Let `T ⊆ Map(A, A)` carry the compact-open topology.
A map `φ : A ×_S X → A ×_S X'` over `B` is an S-equivalence exactly when it comes from an
`S`-equivariant map `f : X → X'` over `B`: `φ[a, x] = [a, f x]`. -/
theorem remark_V_3_2_S_equivalence [T2Space T] [T2Space A] [T2Space X] [T2Space X'] [T2Space B]
    (hX : HasEquivariantCharts S pX)
    (hX' : HasEquivariantCharts S pX') (hT : IsEmbedding (actionMap (T := T) A))
    (φ : {φ : C(BalancedProduct S A X, BalancedProduct S A X') //
      ∀ z, balancedProj S A pX' (φ z) = balancedProj S A pX z}) :
    IsGroupEquivalence hX hX' S φ ↔
      ∃ f : C(X, X'), (∀ (s : S) x, f (s • x) = s • f x) ∧ (∀ x, pX' (f x) = pX x) ∧
        ∀ a x, φ.1 (BalancedProduct.mk S a x) = BalancedProduct.mk S a (f x) :=
  isGroupEquivalence_iff_exists_equivariantMap hX hX' hT φ

/-- **Remark on inverses of T- and S-equivalences** (p. 237). For a locally compact space `A` and
`T ⊆ Map(A, A)` with the compact-open topology, a T- (or S-) equivalence
`φ : A ×_S X → A ×_S X'` is invertible to a T- (or S-) equivalence `A ×_S X' → A ×_S X`; this
holds for `L`-equivalences for any subgroup `L` of `T`, the cases `L = ⊤` and `L = S` giving
T- and S-equivalences. -/
theorem remark_V_3_2_inverse [T2Space T] [T2Space A] [T2Space X] [T2Space X'] [T2Space B]
    [LocallyCompactSpace A] (hX : HasEquivariantCharts S pX)
    (hX' : HasEquivariantCharts S pX') (hT : IsEmbedding (actionMap (T := T) A))
    {L : Subgroup T}
    {φ : {φ : C(BalancedProduct S A X, BalancedProduct S A X') //
      ∀ z, balancedProj S A pX' (φ z) = balancedProj S A pX z}}
    (hφ : IsGroupEquivalence hX hX' L φ) :
    ∃ φ' : {φ' : C(BalancedProduct S A X', BalancedProduct S A X) //
        ∀ z, balancedProj S A pX (φ' z) = balancedProj S A pX' z},
      IsGroupEquivalence hX' hX L φ' ∧ (∀ z, φ'.1 (φ.1 z) = z) ∧ ∀ z, φ.1 (φ'.1 z) = z :=
  exists_inverse_isGroupEquivalence hX hX' hT hφ

end Equivalences

/-! ## Section V.4: equivariant maps of homogeneous spaces -/

section Proposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G] [CompactSpace G]

include I

omit [FiniteDimensional ℝ E] in
/-- **Proposition V.4.3**, first statement (p. 245). Let `H` and `K` be closed subgroups of the
compact Lie group `G`. An equivariant map `φ : G/H → G/K` is determined by the point
`φ(eH) ∈ (G/K)^H`, every point of `(G/K)^H` occurs, and `φ, ψ` are equivalent exactly when
`φ(eH)` and `ψ(eH)` lie in one orbit of `N(H)/H × N(K)/K` (`N(H)/H` acting on the left and
`N(K)/K` on the right): this is a natural one-one correspondence between the equivalence classes
of equivariant maps `G/H → G/K` and these orbits. -/
theorem proposition_V_4_3 {H K : Subgroup G} (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) :
    (∀ φ : EquivariantMap G (G ⧸ H) (G ⧸ K), φ ((1 : G) : G ⧸ H) ∈ fixedPointsNormalizer H K) ∧
    (∀ q ∈ fixedPointsNormalizer H K,
      ∃! φ : EquivariantMap G (G ⧸ H) (G ⧸ K), φ ((1 : G) : G ⧸ H) = q) ∧
    ∀ φ ψ : EquivariantMap G (G ⧸ H) (G ⧸ K), AreEquivalentMaps φ ψ ↔
      ∃ a ∈ Subgroup.normalizer (H : Set G), ∃ b ∈ Subgroup.normalizer (K : Set G), ∃ g : G,
        φ ((1 : G) : G ⧸ H) = g ∧ ψ ((1 : G) : G ⧸ H) = ((a * g * b : G) : G ⧸ K) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine ⟨apply_one_mem_fixedPointsNormalizer H K, fun q hq => ?_,
    fun φ ψ => areEquivalentMaps_iff H K hH hK φ ψ⟩
  refine ⟨(cosetMapEquiv H K).symm ⟨q, hq⟩, ?_, fun φ hφ => ?_⟩
  · change ((cosetMapEquiv H K).symm ⟨q, hq⟩ : EquivariantMap G (G ⧸ H) (G ⧸ K))
      ((1 : G) : G ⧸ H) = q
    rw [← coe_cosetMapEquiv_apply, Equiv.apply_symm_apply]
  · exact equivariantMap_eq_of_apply_one (by
      rw [hφ, ← coe_cosetMapEquiv_apply, Equiv.apply_symm_apply])

omit [FiniteDimensional ℝ E] in
/-- **Proposition V.4.3**, pairs of subgroups (p. 245). Let `H` and `K` be closed subgroups of
the compact Lie group `G`. The equivalence classes of equivariant maps `G/H → G/K` are in
one-one correspondence with the simultaneous conjugacy classes of pairs `(H', K')` with
`H' ⊆ K'`, `H'` conjugate to `H` and `K'` conjugate to `K`: the map `φ` gives the pair
`(H, G_{φ(eH)})`, which is such a pair; two maps are equivalent exactly when their pairs are
simultaneously conjugate; and every such pair is simultaneously conjugate to the pair of a map. -/
theorem proposition_V_4_3_pairs {H K : Subgroup G} (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) :
    (∀ φ : EquivariantMap G (G ⧸ H) (G ⧸ K), H ≤ stabilizer G (φ ((1 : G) : G ⧸ H)) ∧
      ∃ d : G, K.map (MulAut.conj d).toMonoidHom = stabilizer G (φ ((1 : G) : G ⧸ H))) ∧
    (∀ φ ψ : EquivariantMap G (G ⧸ H) (G ⧸ K), AreEquivalentMaps φ ψ ↔
      ∃ c : G, H.map (MulAut.conj c).toMonoidHom = H ∧
        (stabilizer G (φ ((1 : G) : G ⧸ H))).map (MulAut.conj c).toMonoidHom =
          stabilizer G (ψ ((1 : G) : G ⧸ H))) ∧
    ∀ H' K' : Subgroup G, H' ≤ K' → ∀ c d : G, H.map (MulAut.conj c).toMonoidHom = H' →
      K.map (MulAut.conj d).toMonoidHom = K' →
      ∃ φ : EquivariantMap G (G ⧸ H) (G ⧸ K),
        (stabilizer G (φ ((1 : G) : G ⧸ H))).map (MulAut.conj c).toMonoidHom = K' := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine ⟨fun φ => ⟨le_stabilizer_apply_one H K φ, ?_⟩,
    fun φ ψ => areEquivalentMaps_iff_exists_conj H K hH hK φ ψ,
    fun H' K' hHK c d hc hd => exists_stabilizer_conj_eq H K hHK hc hd⟩
  obtain ⟨d, hd⟩ := QuotientGroup.mk_surjective (φ ((1 : G) : G ⧸ H))
  exact ⟨d, by rw [← hd, stabilizer_coset_mk]⟩

omit [FiniteDimensional ℝ E] in
/-- **Proposition V.4.3**, second statement (p. 245). For closed subgroups `H ⊆ K` of the compact
Lie group `G`, there is precisely one equivalence class of equivariant maps `G/H → G/K` if and
only if `(G/K)^H = N(H) N(K) / K`. -/
theorem proposition_V_4_3_unique {H K : Subgroup G} (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (hHK : H ≤ K) :
    Nonempty (EquivariantMap G (G ⧸ H) (G ⧸ K)) ∧
      ((∀ φ ψ : EquivariantMap G (G ⧸ H) (G ⧸ K), AreEquivalentMaps φ ψ) ↔
        ∀ q ∈ fixedPointsNormalizer H K, ∃ a ∈ Subgroup.normalizer (H : Set G),
          ∃ b ∈ Subgroup.normalizer (K : Set G), q = ((a * b : G) : G ⧸ K)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact ⟨⟨homogeneousMap H K 1 fun h hh => by simpa using hHK hh⟩,
    forall_areEquivalentMaps_iff H K hH hK hHK⟩

omit [FiniteDimensional ℝ E] in
/-- **Proposition V.4.3**, transitive normalizer (p. 245). For closed subgroups `H ⊆ K` of the
compact Lie group `G`, if `N(H)` is transitive on `(G/K)^H`, then there is precisely one
equivalence class of equivariant maps `G/H → G/K`. -/
theorem proposition_V_4_3_transitive {H K : Subgroup G} (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (hHK : H ≤ K)
    [IsPretransitive (Subgroup.normalizer (H : Set G)) (fixedPointsNormalizer H K)]
    (φ ψ : EquivariantMap G (G ⧸ H) (G ⧸ K)) : AreEquivalentMaps φ ψ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact forall_areEquivalentMaps_of_isPretransitive H K hH hK hHK φ ψ

/-- **Proposition V.4.3**, connected fixed set (p. 245). For closed subgroups `H ⊆ K` of the
compact Lie group `G` with `(G/K)^H` connected, `N(H)` is transitive on `(G/K)^H`, and there is
precisely one equivalence class of equivariant maps `G/H → G/K`. -/
theorem proposition_V_4_3_connected {H K : Subgroup G} (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (hHK : H ≤ K)
    (hc : IsConnected (fixedPointsNormalizer H K : Set (G ⧸ K))) :
    IsPretransitive (Subgroup.normalizer (H : Set G)) (fixedPointsNormalizer H K) ∧
      ∀ φ ψ : EquivariantMap G (G ⧸ H) (G ⧸ K), AreEquivalentMaps φ ψ :=
  ⟨isPretransitive_fixedPointsNormalizer_of_isPreconnected I hH hK hc.isPreconnected,
    forall_areEquivalentMaps_of_isPreconnected I hH hK hHK hc.isPreconnected⟩

/-- **Remark after Proposition V.4.3** (p. 246). Let the compact Lie group `G` act on `ℝ^(n+2)`
by orthogonal linear maps (a subgroup of `O(n+2)`), transitively on the unit sphere `S^(n+1)`. Let
`K = G ∩ O(n+1)` and `H = G ∩ O(n)` be the subgroups fixing the last basis vector, and the last
two basis vectors. Then there is just one equivariant map `G/H → G/K` up to equivalence, since
`(G/K)^H` is connected (`TopComb.forall_areEquivalentMaps_of_sphere`). -/
theorem remark_V_4_3 {n : ℕ} [DistribMulAction G (EuclideanSpace ℝ (Fin (n + 2)))]
    [SMulCommClass G ℝ (EuclideanSpace ℝ (Fin (n + 2)))]
    [ContinuousSMul G (EuclideanSpace ℝ (Fin (n + 2)))]
    (hnorm : ∀ (g : G) (v : EuclideanSpace ℝ (Fin (n + 2))), ‖g • v‖ = ‖v‖)
    (htrans : ∀ v : EuclideanSpace ℝ (Fin (n + 2)), ‖v‖ = 1 →
      ∃ g : G, g • EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ) = v) :
    Nonempty (EquivariantMap G
      (G ⧸ (stabilizer G (EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ)) ⊓
        stabilizer G (EuclideanSpace.single (Fin.castSucc (Fin.last n)) (1 : ℝ))))
      (G ⧸ stabilizer G (EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ)))) ∧
    ∀ φ ψ : EquivariantMap G
      (G ⧸ (stabilizer G (EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ)) ⊓
        stabilizer G (EuclideanSpace.single (Fin.castSucc (Fin.last n)) (1 : ℝ))))
      (G ⧸ stabilizer G (EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ))),
      AreEquivalentMaps φ ψ := by
  refine forall_areEquivalentMaps_of_sphere I hnorm (by simp) ?_ htrans
  have hne : Fin.last (n + 1) ≠ Fin.castSucc (Fin.last n) := (Fin.castSucc_lt_last _).ne'
  have := (EuclideanSpace.basisFun (Fin (n + 2)) ℝ).toBasis.linearIndependent.comp
    ![Fin.last (n + 1), Fin.castSucc (Fin.last n)] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
  convert this using 1
  ext i : 1
  fin_cases i <;> simp

end Proposition

end CompactTransformationGroups
